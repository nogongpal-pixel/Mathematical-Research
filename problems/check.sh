#!/usr/bin/env bash
# The original portable checkers are also distributed inside their ZIPs.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
case "${1:-}" in
    jha-prime-powers|kalita-saikia-6-1|maity-saikia-talukdar-8-7|acko-4-5|n-queens-insertion|n-queens-universal|n-queens-growth)
        if [[ $# != 1 ]]; then echo 'Expected one problem name.' >&2; exit 2; fi
        exec bash "$here/$1/lean/check.sh" ;;
    hook-bias)
        if [[ $# != 1 ]]; then echo 'Expected one problem name.' >&2; exit 2; fi
        cd "$here/hook-bias/lean"
        exec lake env bash check.sh ;;
    a3-symbols|lang-conjecture-vi)
        if [[ $# != 1 ]]; then echo 'Expected one problem name.' >&2; exit 2; fi
        exec bash "$here/$1/check.sh" ;;
    ladder-box)
        if [[ $# != 1 ]]; then echo 'Expected one problem name.' >&2; exit 2; fi
        exec bash "$here/ladder-box/check.sh" ;;
    dousse-kim-7-2)
        if [[ $# != 1 ]]; then echo 'Expected one problem name.' >&2; exit 2; fi
        exec bash "$here/dousse-kim-7-2/Lean/check.sh" ;;
    dousse-kim-4-4) exec bash "$here/check-c.sh" "$@" ;;
    *) exec bash "$here/check-ab.sh" "$@" ;;
esac
