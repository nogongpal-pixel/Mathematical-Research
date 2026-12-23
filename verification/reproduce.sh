#!/usr/bin/env bash
# Usage: bash reproduce.sh <repo-root> [jha|four|powers|dk44|dk72|hook|lang|a3|ladder|ks|mst87|acko ...]
# Run after the selected projects' pinned Lean dependencies are installed.
set -euo pipefail
base=$(cd -- "$(dirname -- "$0")" && pwd)
root=$(cd -- "${1:?Pass the root of Mathematical-Research}" && pwd)
shift
if (($# == 0)); then set -- jha four powers dk44 dk72 hook lang a3 ladder ks mst87 acko; fi
export LEAN_NUM_THREADS=1 LEAN_ABORT_ON_PANIC=1
for project in "$@"; do
  stack=65536
  audit=Audit.lean
  case "$project" in
    jha)    dir=lean ;;
    four)   dir=finite-congruences/lean; module=Four ;;
    powers) dir=problems/jha-prime-powers/lean; module=Study ;;
    dk44)   dir=dousse-kim/lean; module=DK; audit="$root/problems/dousse-kim-4-4/Audit.lean" ;;
    dk72)   dir=problems/dousse-kim-7-2/Lean; module=Main; stack=131072 ;;
    hook)   dir=problems/hook-bias/lean; module=Quantitative ;;
    lang)   dir=problems/lang-conjecture-vi/lean; module=Lang12 ;;
    a3)     dir=problems/a3-symbols/lean; module=A3 ;;
    ks)     dir=problems/kalita-saikia-6-1/lean; module=KS ;;
    mst87)  dir=problems/maity-saikia-talukdar-8-7/lean; module=MST87; stack=131072 ;;
    acko)   dir=problems/acko-4-5/lean; module=ACKO; stack=131072 ;;
    ladder) dir=problems/ladder-box/lean; module=LadderBox ;;
    *) printf 'Unknown project %s\n' "$project" >&2; exit 2 ;;
  esac
  (
    cd -- "$root/$dir"
    printf '\n## %s\n' "$dir"
    if [[ "$project" == dk72 ]]; then
      # This project compiles its modules with a larger stack.
      lake env bash -euc '
        export LEAN_PATH="$PWD:${LEAN_PATH:-}"
        while IFS= read -r name; do
          lean -s 131072 -o "$name.olean" "$name.lean"
        done < modules.txt'
      export LEAN_PATH="$PWD:${LEAN_PATH:-}"
    else
      lake build -q
    fi
    check() { lake env lean -j1 --trust=0 -s "$stack" "$@"; }
    check --version
    case "$project" in
      four|ks|mst87|acko)
        if [[ "$project" == four ]]; then
          python3 -B ../check/export_singer.py --check
        fi
        check Audit.lean
        mapfile -t targets < targets.txt
        check --run Replay.lean "$module" "${targets[@]}"
        ;;
      jha)
        check Audit.lean
        check "$root/problems/jha-9-5/Audit.lean"
        check "$root/problems/jha-equation-9/Audit.lean"
        check --run Replay.lean congruence
        check --run Replay.lean real
        ;;
      lang|a3|ladder)
        check -DwarningAsError=true Statements.lean
        check --run Replay.lean
        mapfile -t targets < "$base/$project.targets"
        stack=131072
        check --run "$base/TrustZero.lean" "$module" "${targets[@]}"
        ;;
      *)
        check "$audit"
        mapfile -t targets < <(awk '$1 == "#check" {print $2}' "$audit")
        check --run Replay.lean "$module" "${targets[@]}"
        ;;
    esac
  )
done
