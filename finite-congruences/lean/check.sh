#!/usr/bin/env bash
# Run with bash after installing the toolchain and Mathlib cache.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_ABORT_ON_PANIC=1
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake env lean --version
lake build Four
lake env lean Audit.lean
targets=()
while read -r name; do
  targets+=("$name")
done <targets.txt
lake env lean -s 65536 --run Replay.lean Four "${targets[@]}"
