#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_ABORT_ON_PANIC=1
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake env lean --version
lake build QueensInsertion
lake env lean -DwarningAsError=true Audit.lean
mapfile -t targets <targets.txt
diff -u targets.txt <(awk '/^#check / {print $2}' Audit.lean)
diff -u targets.txt <(awk '/^#print axioms / {print $3}' Audit.lean)
lake env lean -j1 --trust=0 -s 131072 --run Replay.lean QueensInsertion "${targets[@]}"
