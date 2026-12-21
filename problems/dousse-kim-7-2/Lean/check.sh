#!/usr/bin/env bash
# Run in the project directory after lake exe cache get.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
if [[ "${1:-}" != "--inside-lake" ]]; then
  exec lake env bash check.sh --inside-lake
fi
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
mkdir -p logs
{
  lean --version
  while IFS= read -r name; do
    echo "Building $name"
    lean -s 131072 -o "$name.olean" "$name.lean"
  done < modules.txt
} 2>&1 | tee logs/build.txt
bash verify.sh
