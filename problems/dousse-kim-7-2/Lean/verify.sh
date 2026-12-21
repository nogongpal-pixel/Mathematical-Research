#!/usr/bin/env bash
set -euo pipefail
export LEAN_NUM_THREADS=1
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
mkdir -p logs
mapfile -t targets <targets.txt
lean --version
lean -s 131072 Audit.lean | tee logs/types.txt
lean -s 131072 --run Replay.lean Main "${targets[@]}" | tee logs/replay.txt
test "$(grep -c '^PASS:' logs/replay.txt)" = "${#targets[@]}"
