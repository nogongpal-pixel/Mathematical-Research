#!/usr/bin/env bash
# From this directory, after fetching the pinned Mathlib cache.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_ABORT_ON_PANIC=1
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake env lean --version
lake build Jha
lake env lean Audit.lean
lake env lean -s 65536 --run Replay.lean congruence
lake env lean -s 65536 --run Replay.lean real
