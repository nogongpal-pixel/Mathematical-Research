#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
export LEAN_NUM_THREADS=1
lean --version
for m in Base Counts Cells Progression Comb Constants Gap Indexing Transfer Bridge Reservoir Many Large Normal Growth Ratio LogBounds MainResult Quantitative; do
  echo "Building $m"
  lean -o "$m.olean" "$m.lean"
done
lean Audit.lean
lean --run Replay.lean Quantitative Hook.congr_mean Hook.growth Hook.congr_limit Hook.congr_ratio Hook.rogers_ramanujan Hook.little_gollnitz Hook.rr_limsup Hook.lg_limsup
