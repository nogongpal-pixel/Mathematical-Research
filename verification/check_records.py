"""Cross-check the replay records against their problem audits (no Lean invocation)."""
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PROBLEMS = ROOT / "problems"
FINITE = ROOT / "finite-congruences" / "lean"
RECORDS = HERE / "records"


def require(test, msg):
    if not test:
        raise ValueError(msg)


def lines(path):
    return path.read_text(encoding="utf-8").splitlines()


def audit(path):
    return [s.split()[1] for s in lines(path) if s.startswith("#check ")]


def record(path, expected, runs=1):
    data = path.read_text(encoding="utf-8")
    found = re.findall(r"^PASS: (\S+) and its dependencies replayed at trust level zero\.$", data, re.M)
    axioms = re.findall(r"^Axiom: (\S+)$", data, re.M)
    allowed = ["Classical.choice", "Quot.sound", "propext"]
    require(len(set(expected)) == len(expected) > 0, f"Empty or duplicate target in {path}")
    require(sorted(found) == sorted(expected), f"Target mismatch in {path}")
    require(sorted(axioms) == sorted(allowed * runs), f"Axiom list mismatch in {path}")
    require("error:" not in data and "sorryAx" not in data, f"Failure marker in {path}")
    print(f"{path.relative_to(ROOT)}   {len(found)} targets")
    return set(found)


def check_all():
    selected, union = set(), set()
    for key, paths in {
        "jha": ["jha-equation-9/Audit.lean", "jha-9-5/Audit.lean"],
        "powers": ["jha-prime-powers/lean/Audit.lean"],
        "dk44": ["dousse-kim-4-4/Audit.lean"],
        "dk72": ["dousse-kim-7-2/Lean/Audit.lean"],
        "hook": ["hook-bias/lean/Audit.lean"],
        "lang": ["lang-conjecture-vi/lean/Statements.lean"],
        "a3": ["a3-symbols/lean/Statements.lean"],
        "ladder": ["ladder-box/lean/Statements.lean"],
    }.items():
        expected = [name for path in paths for name in audit(PROBLEMS / path)]
        if key in {"lang", "a3", "ladder"}:
            names = lines(HERE / (key + ".targets"))
            require(len(names) == len(expected) and all(
                full == short or full.endswith("." + short)
                for full, short in zip(names, expected)), f"Check {key} qualified names")
            expected = names
        selected.update(record(RECORDS / (key + ".txt"), expected, len(paths)))
    ks = PROBLEMS / "kalita-saikia-6-1"
    names = lines(ks / "lean" / "targets.txt")
    require(audit(ks / "lean" / "Audit.lean") == names, "Kalita–Saikia audit and targets.txt disagree")
    selected.update(record(ks / "verification.txt", names))
    union.update(selected)
    joint = lines(FINITE / "targets.txt")
    require(audit(FINITE / "Audit.lean") == joint, "Joint audit and targets.txt disagree")
    union.update(record(FINITE / "verification.txt", joint))
    for slug in ["guo-schlosser-3", "guo-schlosser-fourth-power", "ni-3-1",
                 "jha-weight-three", "jha-weight-four"]:
        folder = PROBLEMS / slug
        names = audit(folder / "Audit.lean")
        require(set(names) <= set(joint), f"{slug} missing from joint audit")
        selected.update(record(folder / "verification.txt", names))
    print(f"{len(selected)} problem targets, {len(union - selected)} additional joint targets, "
          f"{len(union)} distinct declarations.")


if __name__ == "__main__":
    check_all()
