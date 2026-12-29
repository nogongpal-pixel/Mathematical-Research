#!/usr/bin/env python3
"""Rebuild all modules from source and replay named results with Lean 4.19.0."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import os
import re
import subprocess

ROOT = Path(__file__).resolve().parent
LEAN = ["lean", "-j1", "-s", "131072", "-DwarningAsError=true"]

def run(args, work):
    env = dict(os.environ, LEAN_PATH=str(work), LEAN_NUM_THREADS="1")
    proc = subprocess.run(args, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True)
    if proc.returncode:
        raise RuntimeError(" ".join(args) + "\n" + proc.stdout)
    return proc.stdout

def build(work, done):
    src = {p.stem: p.read_bytes() for p in ROOT.glob("*.lean") if p.stem != "Replay"}
    deps = {key: [m for m in re.findall(r"^import\s+(\w+)", b.decode(), re.M) if m != "Std"]
            for key,b in src.items()}
    def compile_one(key):
        digest = hashlib.sha256(src[key] + b"".join(done[m] for m in deps[key])).digest()
        if done.get(key) != digest:
            out = run(LEAN + ["-o", str(work / (key + ".olean")), key + ".lean"], work)
            if "sorryAx" in out:
                raise RuntimeError(out)
            print("Checked", key, hashlib.sha256(src[key]).hexdigest(), flush=True)
            if key == "Main":
                print(out, flush=True)
        return digest
    pending = set(src)
    with ThreadPoolExecutor(max_workers=3) as pool:
        tasks = {}
        while pending or tasks:
            ready = [name for name in pending if all(m in src and m not in pending and
                     m not in tasks for m in deps[name])]
            for name in sorted(ready, key=lambda n: (n != "Seeds", n)):
                tasks[name] = pool.submit(compile_one, name)
                pending.remove(name)
            if not tasks:
                raise RuntimeError("Missing import or cyclic dependency " + repr(pending))
            from concurrent.futures import wait, FIRST_COMPLETED
            results, _ = wait(tasks.values(), return_when=FIRST_COMPLETED)
            for key in list(tasks):
                if tasks[key] in results:
                    done[key] = tasks.pop(key).result()
    assert all((ROOT/(m+".lean")).read_bytes() == body for m,body in src.items())
    return len(src)

def replay(work):
    names = (ROOT/"targets.txt").read_text().split()
    print("Replaying", len(names), "selected results and all dependencies.", flush=True)
    print(run(LEAN + ["--trust=0", "--run", "Replay.lean", "Main", *names], work), flush=True)

if __name__ == "__main__":
    with TemporaryDirectory(prefix="queens-lean-") as d:
        work = Path(d)
        print(run(["lean", "--version"], work), flush=True)
        print("Compiled", build(work, {}), "modules from a clean directory.", flush=True)
        replay(work)
