#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_ABORT_ON_PANIC=1
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake env lean --version
lake build Study
lake env lean Audit.lean
mapfile -t targets < targets.txt
lake env lean -s 65536 --run Replay.lean Study "${targets[@]}"
