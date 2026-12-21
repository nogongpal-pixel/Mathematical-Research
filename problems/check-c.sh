#!/usr/bin/env bash
# Route older entries to their original, byte-for-byte portable checker.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# == 0 && -f "$here/lean/DK.lean" ]]; then
    project="$here/lean"
    audit="$project/Audit.lean"
elif [[ $# == 1 && $1 == dousse-kim-4-4 ]]; then
    project="$here/../dousse-kim/lean"
    audit="$here/dousse-kim-4-4/Audit.lean"
else
    exec bash "$here/check-ab.sh" "$@"
fi
cd "$project"
export LEAN_ABORT_ON_PANIC=1
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake env lean --version
lake build DK
lake env lean "$audit"
lake env lean -s 65536 --run Replay.lean DK DK.dousse_kim_4_4
