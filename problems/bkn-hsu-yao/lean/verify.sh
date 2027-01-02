#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C.UTF-8
build=$(mktemp -d)
trap 'rm -f "$build"/*.olean; rmdir "$build"' EXIT
export LEAN_PATH="$build"
lean --version
for file in Bounds Euler Shells Count Locality Slice Jet Strata Anchored Strings Inertia KernelGraph Recurrence Planes RankThree Separated LayerTest ExponentTower WeightPass LocalFactors Multiplicities FaceSpan StringRatio FaceCriterion Semisimple PoleFilters; do
  lean -DwarningAsError=true -o "$build/$file.olean" "$file.lean"
done
lean -DwarningAsError=true --run Replay.lean \
  BKN.RankThree.classify BKN.RankThree.residual \
  BKN.Planes.checkE6 BKN.Planes.checkE7 BKN.Planes.checkE8 BKN.Planes.checkF4 BKN.Planes.checkG2 \
  BKN.KernelGraph.Fiber.finite BKN.KernelGraph.liftList BKN.KernelGraph.Tower.transfer \
  BKN.Recurrence.Scheme.existence BKN.Recurrence.Scheme.unique BKN.Recurrence.Scheme.support \
  BKN.Inertia.tame BKN.Inertia.Scalars.change \
  BKN.Strings.order BKN.Strings.multiplicity \
  BKN.Anchored.expose BKN.Anchored.Ops.descend \
  BKN.Strata.Data.assemble BKN.Scalars.unitVolume BKN.Scalars.faceCount BKN.Scalars.twoRays \
  BKN.Pivot.Difference.pivot BKN.Slice.Coeff.preserve BKN.Jet.Extraction.clear \
  BKN.Bounds.support BKN.Bounds.boundary BKN.Bounds.firstRay BKN.Bounds.secondRay \
  BKN.Bounds.dual BKN.Bounds.integral_iff BKN.Bounds.allDual \
  BKN.Scalars.ray₁ BKN.Scalars.ray₂ BKN.Scalars.obstruction \
  BKN.Scalars.fibre_eq BKN.Scalars.face BKN.Scalars.noTwist \
  BKN.Separated.Filter.injective BKN.Separated.Test.saturate BKN.LayerTest.Diagram.faithful \
  BKN.LayerTest.Diagram.regular BKN.ExponentTower.Ops.Filtration.remove BKN.ExponentTower.Ops.Filtration.span \
  BKN.ExponentTower.Ops.Filtration.transfer BKN.WeightPass.Ray.sweep BKN.WeightPass.Family.allRays \
  BKN.WeightPass.System.allRanks BKN.LocalFactors.LinearFactor.two BKN.LocalFactors.LinearFactor.finite_iff \
  BKN.LocalFactors.LinearFactor.lowerBound BKN.LocalFactors.Euler.coprime BKN.LocalFactors.Euler.divides \
  BKN.LocalFactors.LinearFactor.change BKN.LocalFactors.LinearFactor.descend BKN.LocalFactors.spanClear \
  BKN.LocalFactors.Scale.disjoint BKN.LocalFactors.Scale.reduce BKN.LocalFactors.Scale.fullPoles \
  BKN.Faces.Datum.Detection.necessary BKN.Faces.Datum.residual BKN.Faces.Datum.mixed \
  BKN.Faces.Datum.Rows.Expansion.generic BKN.Faces.Datum.Rows.Expansion.sufficient BKN.Faces.Datum.criterion \
  BKN.LocalFactors.Scale.recover BKN.LocalFactors.Scale.injectGamma BKN.Faces.Datum.localOfSame \
  BKN.Faces.Datum.localOfRatio \
  BKN.LocalFactors.LinearFactor.extend BKN.LocalFactors.LinearFactor.onePole BKN.LocalFactors.LinearFactor.filters \
  BKN.LocalFactors.SeriesLaw.sharp BKN.LocalFactors.SeriesLaw.reaches BKN.LocalFactors.SeriesLaw.forces \
  BKN.LocalFactors.Coefficients.necessary BKN.LocalFactors.Coefficients.sufficient
sha256sum *.lean lean-toolchain verify.sh
