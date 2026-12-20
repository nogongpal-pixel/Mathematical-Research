#!/usr/bin/env bash
# In a clone use "bash problems/check.sh SLUG". In a problem ZIP use "bash check.sh".
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ -d "$here/lean" && -f "$here/lean/Audit.lean" && $# == 0 ]]; then
    project="$here/lean"
    audit="$project/Audit.lean"
elif [[ $# == 1 && $1 =~ ^[a-z0-9-]+$ && -f "$here/$1/Audit.lean" ]]; then
    audit="$here/$1/Audit.lean"
    project="$here/../lean"
    if grep -q '^import Four\.' "$audit"; then project="$here/../finite-congruences/lean"; fi
else
    echo 'In the repository, run bash problems/check.sh <problem-folder-name>.' >&2
    echo 'In a single-problem package, run bash check.sh.' >&2
    exit 2
fi
cd "$project"
export LEAN_ABORT_ON_PANIC=1
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
module=$(awk '/^import /{print $2}' "$audit")
targets=()
while read -r name; do targets+=("$name"); done < <(awk '/^#check /{print $2}' "$audit")
case "$module" in
    Jha) args=(real) ;;
    Jha.Congruence) args=(congruence) ;;
    Four.*) args=("$module" "${targets[@]}") ;;
    *) echo "Unknown entry module $module" >&2; exit 2 ;;
esac
if [[ ${#targets[@]} -eq 0 ]]; then echo "Empty audit" >&2; exit 2; fi
lake env lean --version
lake build "$module"
lake env lean "$audit"
lake env lean -s 65536 --run Replay.lean "${args[@]}"
