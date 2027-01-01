#!/usr/bin/env bash
# Model ID: GPT-6 (exact ID unavailable)
# Pass the directory of the pinned mathlib checkout. See ../README.md.
set -euo pipefail
export LC_ALL=C.UTF-8
mathlib=$(cd "${1:?pass the mathlib v4.24.0 checkout directory}" && pwd)
cd "$(dirname "$0")"
pin=f897ebcf72cd16f89ab4577d0c826cd14afaafc7
test "$(git -C "$mathlib" rev-parse HEAD)" = "$pin" || { echo "expected mathlib $pin" >&2; exit 1; }
unset LEAN_PATH
lean --version
echo "mathlib $pin"
build=$(mktemp -d)
trap 'rm -f "$build"/*.olean; rmdir "$build"' EXIT
mapfile -t modules < <(awk '/^import Mathlib\./ {gsub(/[.]/,"/",$2); print $2".lean"}' *.lean | sort -u)
if [[ ${BKN_OFFLINE:-0} != 1 ]]; then
  (cd "$mathlib" && USE_FRO_CACHE="${USE_FRO_CACHE:-1}" lake exe cache get "${modules[@]}") >&2
fi
mlpath=$(cd "$mathlib" && lake env printenv LEAN_PATH)
export LEAN_PATH="$build"
(
  cd ../lean
  for file in Bounds Euler Shells Count; do
    lean -DwarningAsError=true -o "$build/$file.olean" "$file.lean"
  done
)
export LEAN_PATH="$build:$mlpath"
for file in Imports Haar Obstruction Expansion FiniteShell Unique LaurentBound Laurent Torus Perfect Characters Size MaxEntry Box Integral Witness Generic Unitary CircleTest FiniteModel Invariant Principal GroupTest; do
  lean -DwarningAsError=true -o "$build/$file.olean" "$file.lean"
done
lean -DwarningAsError=true --run ReplayHaar.lean BKN.Five.integrable BKN.Five.outside BKN.Five.boundaryMass BKN.Five.noFiniteSupport BKN.Five.noLaurent \
  BKN.Five.noTorusTest BKN.Five.sl2CharacterTrivial BKN.Five.cancellation BKN.Five.noCharacter \
  BKN.Five.boxCriterion BKN.Five.integral_eq BKN.Five.signedSum BKN.Five.fails BKN.Five.witness \
  BKN.Locality.uniformTail BKN.Locality.unitaryTail \
  BKN.Five.circleFails BKN.Five.finiteModelWitness BKN.Five.box_left BKN.Five.box_right \
  BKN.Five.unfoldZeta BKN.Five.failsZeta BKN.Five.groupWitness
sha256sum *.lean lean-toolchain verify.sh ../lean/{Bounds,Euler,Shells,Count}.lean
