"""Regenerate the small counts, compare the typeset table, and check the two rational bounds."""
import csv
import io
from math import prod
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
raw = subprocess.check_output([sys.executable, "-B", str(root / "count_check.py")], text=True)
if raw != (root / "counts.csv").read_text():
    raise ValueError("The two exact searches do not reproduce counts.csv")
records = list(csv.DictReader(io.StringIO(raw)))
if [int(r["n"]) for r in records] != list(range(1, 30)):
    raise ValueError("Expected exactly the board orders 1 through 29")
expected = {int(r["n"]): (int(r["k"]), int(r["direct_a"]), int(r["matching_B"]))
            for r in records if int(r["n"]) > 1 and int(r["r"]) <= 1}
table = (root / "main.tex").read_text().split(r"\midrule", 1)[1].split(r"\bottomrule", 1)[0]
seen = {}
for line in table.strip().splitlines():
    row = list(map(int, re.findall(r"\d+", line)))
    if len(row) != 8:
        raise ValueError(line)
    for n, k, a, b in [row[:4], row[4:]]:
        if n in seen or n // 4 != k or 2**k * b != a:
            raise ValueError((n, k, a, b))
        seen[n] = (k, a, b)
if seen != expected:
    raise ValueError("The appendix differs from the small-board search")
if not 100**49 * 254**(255*147) * 7**84 > 13**49 * 255**(255*147) * prod(j**(4*j) for j in range(1,7)):
    raise ValueError("Lower grid test failed")
if not 4 * 1250 * 8192**(3*8192) < 249 * 8193**(3*8192):
    raise ValueError("Upper grid test failed")
print("Verified all 29 orders, 14 printed table entries and both explicit integer comparisons.")

