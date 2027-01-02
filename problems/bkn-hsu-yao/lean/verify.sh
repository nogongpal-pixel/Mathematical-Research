#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C.UTF-8
build=$(mktemp -d)
trap 'rm -f "$build"/*.olean; rmdir "$build"' EXIT
export LEAN_PATH="$build"
lean --version
for file in Bounds Euler Shells Count Locality Slice Jet Strata Anchored Strings Inertia KernelGraph Recurrence Planes RankThree; do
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
  BKN.Scalars.fibre_eq BKN.Scalars.face BKN.Scalars.noTwist
sha256sum *.lean lean-toolchain verify.sh
