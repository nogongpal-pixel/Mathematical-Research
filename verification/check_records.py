"""Cross-check the replay records against their problem audits (no Lean invocation)."""
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PROBLEMS = ROOT / "problems"
FINITE = ROOT / "finite-congruences" / "lean"
RECORDS = HERE / "records"
MST87 = PROBLEMS / "maity-saikia-talukdar-8-7"
# Replay.lean reports this list only after checking that each dependency is absent.
MST87_EXCLUSIONS = (
    "Absent from proof dependencies: [MST87.FiniteCriterion, MST87.ShortCriterion, "
    "MST87.Initial, MST87.ShortInitial, MST87.small_initial, MST87.first_23, "
    "MST87.short_extend, MST87.conjecture_8_7_of_inputs, "
    "MST87.conjecture_8_7_of_short_criterion, sorryAx, Lean.ofReduceBool, Lean.ofReduceNat]"
)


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
    if path == MST87 / "verification.txt":
        raw = (MST87 / "kernel-raw.txt").read_text(encoding="utf-8")
        require(data.endswith(raw), "MST 8.7 and its raw replay log disagree")
        require(raw.splitlines().count(MST87_EXCLUSIONS) == 1, "Check MST 8.7 exclusions")
        data = data.replace(MST87_EXCLUSIONS, "", 1)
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
    names = lines(MST87 / "lean" / "targets.txt")
    require(audit(MST87 / "lean" / "Audit.lean") == names, "MST 8.7 audit and targets.txt disagree")
    selected.update(record(MST87 / "verification.txt", names))
    acko = PROBLEMS / "acko-4-5"
    names = lines(acko / "lean" / "targets.txt")
    require(audit(acko / "lean" / "Audit.lean") == names, "ACKO audit and targets.txt disagree")
    require({"ACKO.positive_expansion", "ACKO.acko_4_5", "ACKO.strict_iff", "ACKO.equality_iff"}
            <= set(names), "Missing an ACKO expansion, inequality or threshold theorem")
    selected.update(record(acko / "verification.txt", names))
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
