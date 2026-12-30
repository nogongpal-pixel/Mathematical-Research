"""Build MirrorPeriods, export its public theorems and replay their closure in Lean's empty kernel."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

AUDIT = Path("audit")
ARCHIVE = Path(os.getenv("MIRROR_EXPORT", "../MirrorPeriods-kernel.ndjson.gz")).resolve()
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
TARGETS = AUDIT / "theorems.txt"
STATUS = AUDIT / "status.txt"
SOURCES = AUDIT / "sources.sha256"


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def manifest():
    files = [Path(p) for p in ("lean-toolchain", "lakefile.toml", "lake-manifest.json",
                              "verify.sh", "crosscheck.sh", "MirrorPeriods.lean", "scripts/Discover.lean", __file__)]
    files[-1] = files[-1].resolve().relative_to(Path.cwd())
    for base in ("MirrorPeriods",):
        files.extend(Path(base).rglob("*.lean"))
    return "".join(f"{sha(p)}  {p}\n" for p in sorted(files))


def run(log, *cmd, output=None):
    print("+", *cmd[:5], "..." if len(cmd) > 5 else "", " ->", AUDIT / log)
    with (AUDIT / log).open("wb") as f:
        result = subprocess.run(cmd, stdout=output or f, stderr=f)
    if result.returncode:
        print((AUDIT / log).read_text(errors="replace")[-3000:])
        raise RuntimeError(f"Exit code {result.returncode}. See {AUDIT / log}")


def build():
    run("toolchain.log", "lean", "--version")
    if os.getenv("MIRROR_CACHE") != "0":
        # Fetch only what these sources import. Lake uses lake-manifest.json on a fresh clone.
        modules = set()
        for p in [Path("MirrorPeriods.lean"), *Path("MirrorPeriods").rglob("*.lean")]:
            modules.update(re.findall(r"^(?:(?:public|meta) )*import (Mathlib[.\w]*)",
                                      p.read_text(), re.M))
        lib = Path(".lake/packages/mathlib/.lake/build/lib/lean")
        missing = [m for m in sorted(modules) if not (lib / (m.replace(".", "/") + ".olean")).exists()]
        if missing:
            run("cache.log", "lake", "exe", "cache", "get", *missing)
    run("build.log", "lake", "build", "MirrorPeriods")


def discover():
    run("discover.log", "lake", "env", "lean", "scripts/Discover.lean")
    lines = (AUDIT / "discover.log").read_text().splitlines()
    modules = {s[7:] for s in lines if s.startswith("module ")}
    expected = {"MirrorPeriods"} | {".".join(p.with_suffix("").parts) for p in Path("MirrorPeriods").rglob("*.lean")}
    require(modules == expected, f"Module mismatch: {expected ^ modules}")
    names = sorted(s[8:] for s in lines if s.startswith("theorem "))
    require(names and len(names) == len(set(names)), "Missing or duplicate targets")
    TARGETS.write_text("".join(f"{n}\n" for n in names))
    print(f"Found {len(names)} public theorem declarations, including generated ones.")
    return names


def check_axioms(names):
    src = AUDIT / "Axioms.lean"
    src.write_text("import MirrorPeriods\n" +
                   "".join(f"#print axioms {n}\n" for n in names))
    run("axioms.log", "lake", "env", "lean", str(src))
    seen = []
    for line in (AUDIT / "axioms.log").read_text().splitlines():
        m = re.fullmatch(r"'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line)
        if not m:
            continue
        found = {s.strip() for s in (m[2] or "").split(",") if s.strip()}
        require(found <= ALLOWED, f"Unapproved axiom: {line}")
        seen.append(m[1])
    require(sorted(seen) == names, "Incomplete #print axioms output. See audit/axioms.log")


def inspect_export(path, names):
    # The pinned exporter uses one JSON object per line. Resolve interned names
    # and check the actual declarations passed to the kernel, independently of #print.
    table = {0: ""}
    axioms, missing = set(), set(names)
    with path.open("rb") as f:
        for line in f:
            if line.startswith(b'{"in":'):
                row = json.loads(line)
                part = row.get("str", row.get("num"))
                prefix = table[part["pre"]]
                atom = str(part.get("str", part.get("i")))
                table[row["in"]] = prefix + "." + atom if prefix else atom
            elif line.startswith(b'{"thm":'):
                missing.discard(table[json.loads(line)["thm"]["name"]])
            elif line.startswith(b'{"axiom":'):
                axioms.add(table[json.loads(line)["axiom"]["name"]])
    require(not missing, f"Missing exported theorems: {sorted(missing)}")
    require(axioms <= ALLOWED, f"Unapproved exported axioms: {axioms - ALLOWED}")
    return ", ".join(sorted(axioms))


def replay(path, saved=False):
    # elan need only provide the lean shim for offline replay.
    if saved:
        prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
        cmd = [str(Path(prefix) / "bin" / "leanchecker")]
    else:
        cmd = ["lake", "env", "leanchecker"]
    log = "replay.log" if saved else "kernel.log"
    run(log, *cmd, "--from-export", str(path))
    require("Lean default kernel accepts the solution" in (AUDIT / log).read_text(),
            "Missing kernel acceptance message")


def full(tmp):
    STATUS.write_text("INCOMPLETE\n")
    source = manifest()
    build()
    names = discover()
    check_axioms(names)
    with tmp.open("wb") as out:
        run("export.log", "lake", "env", "leanexport", "MirrorPeriods", "--", *names, output=out)
    axioms = inspect_export(tmp, names)
    replay(tmp)
    require(manifest() == source, "Sources changed during verification. Rerun ./verify.sh")
    SOURCES.write_text(source)
    # Omit timestamps and temporary names from gzip metadata.
    with tmp.open("rb") as src, ARCHIVE.open("wb") as f:
        with gzip.GzipFile(filename="", fileobj=f, mode="wb", compresslevel=6, mtime=0) as gz:
            shutil.copyfileobj(src, gz, length=1024 * 1024)
    report = ("PASS\n" + (AUDIT / "toolchain.log").read_text().strip() + "\n"
              f"public_theorem_declarations_including_generated={len(names)}\n"
              f"exported_axioms={axioms}\n"
              "kernel=leanchecker --from-export (empty initial environment)\n"
              f"sources_manifest_sha256={sha(SOURCES)}\ntheorems_sha256={sha(TARGETS)}\n"
              f"ndjson_sha256={sha(tmp)}\ngzip_sha256={sha(ARCHIVE)}\n")
    STATUS.write_text(report)
    print(report, "Saved", ARCHIVE)


def saved_replay(tmp):
    report = STATUS.read_text().splitlines()
    require(report[0] == "PASS", "No prior successful verification")
    require("gzip_sha256=" + sha(ARCHIVE) in report, "Archive hash mismatch")
    require("theorems_sha256=" + sha(TARGETS) in report, "Target list hash mismatch")
    with gzip.open(ARCHIVE, "rb") as src, tmp.open("wb") as out:
        shutil.copyfileobj(src, out, length=1024 * 1024)
    require("ndjson_sha256=" + sha(tmp) in report, "Uncompressed hash mismatch")
    inspect_export(tmp, TARGETS.read_text().splitlines())
    replay(tmp, saved=True)
    print("PASS. Saved export replayed. Current sources were not rebuilt.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--replay", action="store_true", help="Replay only the saved closure.")
    args = cli.parse_args()
    AUDIT.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="mirror-kernel-") as d:
        path = Path(d) / "MirrorPeriods.ndjson"
        if args.replay:
            saved_replay(path)
        else:
            full(path)
