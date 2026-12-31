"""Recheck the full logical content of MirrorPeriods from an empty Lean kernel."""
import argparse
from collections import Counter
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
INVENTORY = AUDIT / "discover.log"
COVERAGE = AUDIT / "coverage.tsv"
MODULES = AUDIT / "modules.log"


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
                              "verify.sh", "crosscheck.sh", "MirrorPeriods.lean", "scripts/Discover.lean",
                              "scripts/test_kernel_audit.py", __file__)]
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


def project_modules():
    return {"MirrorPeriods"} | {".".join(p.with_suffix("").parts)
                                 for p in Path("MirrorPeriods").rglob("*.lean")}


def read_inventory(path, expected):
    """Use Name atoms as IDs, so the string '0' and the numeral 0 stay distinct."""
    modules, rows, printed = set(), {}, {}
    module = None
    counts = {m: Counter() for m in expected}
    for line in path.read_text().splitlines():
        if line.startswith("module "):
            module = line[7:]
            require(module in expected and module not in modules, f"Unexpected module: {module}")
            modules.add(module)
            continue
        row = json.loads(line)
        require(module and row["module"] == module, f"Out-of-order declaration: {row}")
        key, name, kind = tuple(row["parts"]), row["name"], row["kind"]
        require(key and name and all(type(p) in (str, int) for p in key), f"Bad name: {row}")
        require(row["roundtrip"] is True and printed.setdefault(name, key) == key,
                f"Name not uniquely addressable: {name}")
        require(row["unsafe"] is False, f"Unsafe declaration: {name}")
        require(kind in ("thm", "def", "opaque", "induct", "ctor", "rec"), f"Invalid kind: {row}")
        require(row["visibility"] in ("public", "private", "internal"), f"Bad visibility: {row}")
        require(set(row["axioms"]) <= ALLOWED, f"Unapproved axiom in {name}: {row['axioms']}")
        require(type(row["partial"]) is bool, f"Missing safety flag: {row}")
        counts[module]["occurrences"] += 1
        if key in rows:
            # Lean can synthesize the same equation lemma in independent modules.
            # Discover.lean also compares the Lean expressions in the module data.
            require(kind == "thm" and dict(rows[key], module=module) == row, f"Conflicting {name}")
            counts[module]["repeated"] += 1
        else:
            rows[key] = row
    require(modules == expected, f"Module mismatch: {expected ^ modules}")
    roots = {}
    for key, row in rows.items():
        c, kind = counts[row["module"]], row["kind"]
        if row["partial"]:
            # Only the auxiliary compiled recursion versions may be outside the roots.
            # Even those would be rejected if referenced anywhere in the closure.
            require(key[-1] == "_unsafe_rec" and kind == "def" and key[:-1] in rows
                    and not rows[key[:-1]]["partial"] and rows[key[:-1]]["kind"] == "def"
                    and rows[key[:-1]]["module"] == row["module"],
                    f"Unmatched partial: {row['name']}")
            c["compiled_only"] += 1
            continue
        c["roots"] += 1
        c[row["visibility"] + "_thm" if kind == "thm" else kind] += 1
        roots[key] = row
    names = sorted(r["name"] for r in roots.values() if r["visibility"] == "public" and r["kind"] == "thm")
    require(names, "No public theorems found")
    cols = ("occurrences", "repeated", "compiled_only", "roots", "public_thm",
            "private_thm", "internal_thm", "def", "opaque", "induct", "ctor", "rec")
    coverage = "module\t" + "\t".join(cols) + "\n"
    for m in sorted(modules):
        coverage += m + "\t" + "\t".join(str(counts[m][k]) for k in cols) + "\n"
    totals = sum(counts.values(), Counter())
    require(totals["occurrences"] == totals["repeated"] + totals["compiled_only"] + len(roots),
            "Unaccounted declarations")
    return roots, names, coverage, totals


def discover():
    run(INVENTORY.name, "lake", "env", "lean", "scripts/Discover.lean")
    roots, names, coverage, totals = read_inventory(INVENTORY, project_modules())
    TARGETS.write_text("".join(f"{n}\n" for n in names))
    COVERAGE.write_text(coverage)
    print(f"Found {len(roots)} logical roots, including {len(names)} public theorems.")
    return roots, names, totals


def check_axioms(names):
    src = AUDIT / "Axioms.lean"
    src.write_text("import MirrorPeriods\nset_option pp.width 100000\n" +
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


def inspect_export(path, roots):
    """Independently resolve the name table in the file the kernel actually reads."""
    table = {0: ()}
    declared, axioms = {}, set()
    allowed = {tuple(n.split(".")) for n in ALLOWED}
    simple = (b'{"thm":', b'{"def":', b'{"opaque":', b'{"axiom":', b'{"quot":')

    def check(kind, record):
        key = table[record["name"]]
        require(key not in declared, f"Duplicate export: {key}")
        require(record.get("isUnsafe", False) is False, f"Unsafe export: {key}")
        if kind == "def":
            require(record["safety"] == "safe", f"Non-kernel definition: {key}")
        if kind == "axiom":
            require(key in allowed, f"Unapproved exported axiom: {key}")
            axioms.add(".".join(key))
        if key in roots:
            require(roots[key]["kind"] == kind, f"Exported wrong kind: {key}, {kind}")
        declared[key] = kind

    with path.open("rb") as f:
        metadata = json.loads(next(f))["meta"]
        require(metadata["format"]["version"] == "3.1.0", "Unexpected LeanExport format")
        for line in f:
            if line.startswith(b'{"in":'):
                row = json.loads(line)
                require(row["in"] not in table, "Repeated interned name")
                if "str" in row:
                    part = row["str"]
                    atom = part["str"]
                    require(type(atom) is str, "Bad string name")
                else:
                    part = row["num"]
                    atom = part["i"]
                    require(type(atom) is int and atom >= 0, "Bad numeric name")
                table[row["in"]] = table[part["pre"]] + (atom,)
            elif line.startswith(simple):
                (kind, record), = json.loads(line).items()
                check(kind, record)
            elif line.startswith(b'{"inductive":'):
                block = json.loads(line)["inductive"]
                for field, kind in (("types", "induct"), ("ctors", "ctor"), ("recs", "rec")):
                    for entry in block[field]:
                        check(kind, entry)
            else:
                # Fail closed if a declaration is encoded with whitespace, reordered
                # keys or a new record type. Expression payloads dominate the file.
                require(b'"ie":' in line or b'"il":' in line, f"Unknown record: {line[:128]}")
    missing = roots.keys() - declared.keys()
    require(not missing, f"Missing {len(missing)} exported roots: {list(missing)[:5]}")
    known = set().union(*(set(r["axioms"]) for r in roots.values()))
    require(axioms == known, f"Axiom discrepancy: {known ^ axioms}")
    return ", ".join(sorted(axioms)), len(declared)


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


def check_modules():
    # Isolate from any parallel Lake build. Extra oleans from removed source files
    # are deliberately detected here. Use a clean build directory if this fails.
    os.environ["LEAN_NUM_THREADS"] = "1"
    run(MODULES.name, "lake", "env", "leanchecker", "-v", "MirrorPeriods")
    replayed = [s[len("replaying "):] for s in MODULES.read_text().splitlines()
                if s.startswith("replaying ")]
    require(sorted(replayed) == sorted(project_modules()), "Module replay list mismatch")


def full(tmp, modules=False):
    STATUS.write_text("INCOMPLETE\n")
    source = manifest()
    build()
    roots, names, totals = discover()
    check_axioms(names)
    targets = sorted(r["name"] for r in roots.values())
    with tmp.open("wb") as out:
        run("export.log", "lake", "env", "leanexport", "MirrorPeriods", "--", *targets, output=out)
    axioms, closure = inspect_export(tmp, roots)
    replay(tmp)
    if modules:
        check_modules()
    require(manifest() == source, "Sources changed during verification. Rerun ./verify.sh")
    SOURCES.write_text(source)
    # Omit timestamps and temporary names from gzip metadata.
    with tmp.open("rb") as src, ARCHIVE.open("wb") as f:
        with gzip.GzipFile(filename="", fileobj=f, mode="wb", compresslevel=6, mtime=0) as gz:
            shutil.copyfileobj(src, gz, length=1024 * 1024)
    report = ("PASS\n" + (AUDIT / "toolchain.log").read_text().strip() + "\n"
              f"modules={len(project_modules())}\n"
              f"declaration_occurrences={totals['occurrences']}\n"
              f"duplicate_theorem_occurrences={totals['repeated']}\n"
              f"compiler_only_companions_excluded={totals['compiled_only']}\n"
              f"kernel_roots={len(roots)}\n"
              f"public_theorem_declarations_including_generated={len(names)}\n"
              f"private_theorem_declarations_including_generated={totals['private_thm']}\n"
              f"internal_theorem_declarations_including_generated={totals['internal_thm']}\n"
              f"exported_declarations_including_dependencies={closure}\n"
              f"exported_axioms={axioms}\n"
              "kernel=leanchecker --from-export (empty initial environment)\n"
              f"sources_manifest_sha256={sha(SOURCES)}\ntheorems_sha256={sha(TARGETS)}\n"
              f"inventory_sha256={sha(INVENTORY)}\ncoverage_sha256={sha(COVERAGE)}\n"
              f"ndjson_sha256={sha(tmp)}\ngzip_sha256={sha(ARCHIVE)}\n")
    if modules:
        report += f"per_module_leanchecker_log_sha256={sha(MODULES)}\n"
    STATUS.write_text(report)
    print(report, "Saved", ARCHIVE)


def verify_saved(tmp):
    report = STATUS.read_text().splitlines()
    require(report[0] == "PASS", "No prior successful verification")
    for field, path in (("gzip", ARCHIVE), ("theorems", TARGETS), ("inventory", INVENTORY),
                        ("coverage", COVERAGE), ("sources_manifest", SOURCES)):
        require(f"{field}_sha256={sha(path)}" in report, f"Hash mismatch for {path}")
    require(SOURCES.read_text() == manifest(), "Sources differ from the recorded snapshot")
    roots, names, coverage, totals = read_inventory(INVENTORY, project_modules())
    require(TARGETS.read_text().splitlines() == names, "Public theorem list mismatch")
    require(COVERAGE.read_text() == coverage, "Coverage table mismatch")
    with gzip.open(ARCHIVE, "rb") as src, tmp.open("wb") as out:
        shutil.copyfileobj(src, out, length=1024 * 1024)
    require("ndjson_sha256=" + sha(tmp) in report, "Uncompressed hash mismatch")
    axioms, closure = inspect_export(tmp, roots)
    require(f"exported_axioms={axioms}" in report and f"kernel_roots={len(roots)}" in report
            and f"exported_declarations_including_dependencies={closure}" in report,
            "Saved export statistics mismatch")


def saved_replay(tmp):
    verify_saved(tmp)
    replay(tmp, saved=True)
    print("PASS. Saved export replayed. Source hashes matched. No rebuild.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--replay", action="store_true", help="Replay only the saved closure.")
    mode.add_argument("--modules", action="store_true",
                      help="Also replay each local module against its own imports.")
    args = cli.parse_args()
    AUDIT.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="mirror-kernel-") as d:
        path = Path(d) / "MirrorPeriods.ndjson"
        if args.replay:
            saved_replay(path)
        else:
            full(path, args.modules)
