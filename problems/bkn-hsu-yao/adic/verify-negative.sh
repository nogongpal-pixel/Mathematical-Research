#!/usr/bin/env bash
# Model ID: GPT-6 (exact ID unavailable)
# Rebuild only the import closure of GradedLine and replay the one negative theorem.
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
trap 'rm -f "$build"/*.olean "$build/ReplayOnly.lean"; rmdir "$build"' EXIT
units=(
  Imports Haar LocalFrobenius CubicWeil WeilDegree Perfect
  Obstruction Unique LaurentBound Expansion FiniteShell Laurent
  Torus Characters Size MaxEntry Box Integral
  Witness Generic Unitary CircleTest FiniteModel Invariant
  Principal GroupTest Cosets Rect Decomposition Iwasawa
  GroupHaar Canonical ScalarTest NormalModel Tate Induced
  MinimalLevi ComplexShell SeriesBridge PolyRoots RankOneTest UnitQuotient
  LaurentModes LineShell Directions Chambers ProjectedSystem HeightGamma
  PolynomialForm ClopenHeight LocalSaturation EuclideanCriterion LineRegular LineSpace
  LineGrowth LineDisc LineFamilies StandardCubic FullCubic LineArtin
  LineCriterion LineReciprocity LineSchur LineCone LineSpectral LineRepresentations
  AffineLine GradedLine
)
mapfile -t modules < <(awk '/^import Mathlib\./ {gsub(/[.]/,"/",$2); print $2".lean"}' "${units[@]/%/.lean}" | sort -u)
if [[ ${BKN_OFFLINE:-0} != 1 ]]; then
  (cd "$mathlib" && USE_FRO_CACHE="${USE_FRO_CACHE:-1}" lake exe cache get "${modules[@]}") >&2
fi
mlpath=$(cd "$mathlib" && lake env printenv LEAN_PATH)
export LEAN_PATH="$build"
(
  cd ../lean
  for file in Bounds Euler Shells Count Anchored LocalFactors Multiplicities StringRatio FaceSpan Separated LayerTest ExponentTower WeightPass FaceCriterion Semisimple; do
    lean -DwarningAsError=true -o "$build/$file.olean" "$file.lean"
  done
)
export LEAN_PATH="$build:$mlpath"

for file in "${units[@]}"; do
  lean -DwarningAsError=true -o "$build/$file.olean" "$file.lean"
done

# Keep the checker unchanged and select the source environment of one module.
sed '/^  let src := (← importModules /c\  let src := (← importModules #[{module := `GradedLine}] {} 0).toKernelEnv' \
  ReplayHaar.lean >"$build/ReplayOnly.lean"
lean -DwarningAsError=true --run "$build/ReplayOnly.lean" BKN.Five.Local.Standard.negative
sha256sum "${units[@]/%/.lean}" lean-toolchain verify-negative.sh ReplayHaar.lean ../lean/{Bounds,Euler,Shells,Count,Anchored,LocalFactors,Multiplicities,StringRatio,FaceSpan,Separated,LayerTest,ExponentTower,WeightPass,FaceCriterion,Semisimple}.lean
