#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_ABORT_ON_PANIC=1
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lean --version
python3 -B generate.py --check
python3 -B construct.py --check
work=$(mktemp -d)
export LEAN_PATH="$work"
for m in Conditions QueensInsertion Construction Tail Range Seeds Matching Bridge Universal; do
    echo "Checking $m.lean"
    lean -j2 -s 131072 -DwarningAsError=true -o "$work/$m.olean" "$m.lean"
done
lean -j1 -s 131072 -DwarningAsError=true Audit.lean
mapfile -t targets <targets.txt
diff -u targets.txt <(awk '/^#check / {print $2}' Audit.lean)
diff -u targets.txt <(awk '/^#print axioms / {print $3}' Audit.lean)
echo 'Rechecking from an initially empty kernel, trust level 0'
lean -j1 -s 131072 --trust=0 --run Replay.lean Universal "${targets[@]}"
python3 -B - "$work" <<'PY'
import sys
from pathlib import Path
d = Path(sys.argv[1])
for item in d.glob('*.olean'):
    item.unlink()
d.rmdir()
PY
