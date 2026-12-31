#!/usr/bin/env bash
# Uses the toolchain pinned in lean-toolchain. Requires Bash, Python 3.9+ and Lean/Lake.
# ./verify.sh          Build, inspect dependencies, export and replay.
# ./verify.sh --modules Also replay each local module against its own imports.
# ./verify.sh --replay Check only the saved kernel closure (no mathlib required).
# MIRROR_EXPORT overrides the default ../MirrorPeriods-kernel.ndjson.gz destination.
# MIRROR_CACHE=0 skips the automatic download of missing mathlib build artifacts.
set -euo pipefail
cd -- "$(dirname -- "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
exec python3 -u scripts/kernel_audit.py "$@"
