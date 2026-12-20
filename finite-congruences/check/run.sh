#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
for prog in termination roots weight3 towers ni; do
    python3 -B "$prog.py"
done
cd weight4
python3 -B check.py
python3 -B combinations.py | cmp - w4cert.json
python3 -B export_lean.py --check
python3 -B samples.py
