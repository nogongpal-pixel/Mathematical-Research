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
  for file in Bounds Euler Shells Count Anchored Separated LayerTest ExponentTower WeightPass LocalFactors Multiplicities FaceSpan StringRatio FaceCriterion Semisimple PoleFilters; do
    lean -DwarningAsError=true -o "$build/$file.olean" "$file.lean"
  done
)
export LEAN_PATH="$build:$mlpath"
for file in Imports Haar Obstruction Expansion FiniteShell Unique LaurentBound Laurent Torus Perfect Characters Size MaxEntry Box Integral Witness Generic Unitary CircleTest FiniteModel Invariant Principal GroupTest Cosets Rect Decomposition GroupHaar Iwasawa Canonical ScalarTest NormalModel Tate Induced MinimalLevi AlgebraPoints Weights CompactPicture Cone Spectral Counterexample DualCone Domain Charts Normalization Symmetric Standard Curves Affine Highest Matrices Closure Projective Artin Reflection Strict TwoFaces FirstOrder JetDet RootData Pinning WeightCone Weyl Weil AllRows ComplexShell SeriesBridge PolyRoots HeightGamma LocalSaturation PolynomialForm ClopenHeight Directions Chambers ProjectedSystem EuclideanCriterion RowCriterion RankOneTest LocalFrobenius CubicWeil StandardCubic LaurentModes UnitQuotient LineShell LineRegular LineSpace LineGrowth LineDisc LineFamilies FullCubic LineArtin LineCriterion WeilDegree LineReciprocity LineCone LineSpectral LineSchur LineRepresentations AffineLine GradedLine; do
  lean -DwarningAsError=true -o "$build/$file.olean" "$file.lean"
done
lean -DwarningAsError=true --run ReplayHaar.lean BKN.Five.integrable BKN.Five.outside BKN.Five.boundaryMass BKN.Five.noFiniteSupport BKN.Five.noLaurent \
  BKN.Five.noTorusTest BKN.Five.sl2CharacterTrivial BKN.Five.cancellation BKN.Five.noCharacter \
  BKN.Five.boxCriterion BKN.Five.integral_eq BKN.Five.signedSum BKN.Five.fails BKN.Five.witness \
  BKN.Locality.uniformTail BKN.Locality.unitaryTail \
  BKN.Five.circleFails BKN.Five.finiteModelWitness BKN.Five.box_left BKN.Five.box_right \
  BKN.Five.unfoldZeta BKN.Five.failsZeta BKN.Five.groupWitness \
  BKN.Five.decomp BKN.Five.sample_equiv BKN.Five.rectMass BKN.Five.chart_integral \
  BKN.Five.iwasawa_of_mass BKN.Five.haarIwasawa BKN.Five.haarFails BKN.Five.haarWitness \
  BKN.Five.absolute_of_scalar BKN.Five.scalarFails BKN.Five.normalObstruction \
  BKN.Five.datum_valid BKN.Five.tate_eq BKN.Five.pair_admissible BKN.Five.pair_identity \
  BKN.Five.necessary_scalar BKN.Five.minimalLeviObstruction BKN.Five.noCentralInclusion \
  BKN.Five.noCentralInclusion_of_tests \
  BKN.Five.normalRing_iff BKN.Five.modelHomeo_eval BKN.Five.algebraObstruction BKN.Five.noAlgebraInclusion \
  BKN.Five.projectedLocalization BKN.Five.normalLocalization BKN.Five.openEmbedding_group BKN.Five.range_group \
  BKN.Five.Binary.form_injective BKN.Five.Binary.eigen_eq BKN.Five.Binary.frobenius_action \
  BKN.Five.Binary.projection_fixed BKN.Five.Binary.matrix_eq_tate \
  BKN.Five.HY.compact_pair BKN.Five.HY.exists_BK BKN.Five.HY.extend_any \
  BKN.Five.HY.punctured BKN.Five.HY.regular_expansion BKN.Five.HY.coefficient_eq BKN.Five.HY.specialize \
  BKN.Five.HY.invariant_iff BKN.Five.HY.euler_const BKN.Five.HY.inverse_eq BKN.Five.HY.borel_implies_minimal \
  BKN.Five.HY.single_counterexample BKN.Five.HY.no_twist \
  BKN.Five.HY.dual_iff BKN.Five.HY.cone_eq BKN.Five.HY.no_cone_twist \
  BKN.Five.regularDomain BKN.Five.regularClosed BKN.Five.normalFraction \
  BKN.Five.projectedFraction BKN.Five.normalization BKN.Five.HY.block_eq BKN.Five.HY.counterexample \
  BKN.Five.Standard.Quad.straighten BKN.Five.Standard.decompose BKN.Five.Standard.leading_independent \
  BKN.Five.Standard.Rate.witness BKN.Five.Standard.Rate.nonpositive BKN.Five.Standard.Rate.detect \
  BKN.Five.Standard.Rate.degrees BKN.Five.Standard.normal_eq BKN.Five.Standard.block_closed \
  BKN.Five.Standard.rational_dense BKN.Five.Standard.ker_sample BKN.Five.Standard.ker_rational \
  BKN.Five.Standard.group_embedding BKN.Five.Standard.group_range BKN.Five.Standard.affine_counterexample \
  BKN.Five.Highest.entries_mul BKN.Five.Highest.torus BKN.Five.Highest.simple \
  BKN.Five.Highest.realizes BKN.Five.Highest.dual_word BKN.Five.Highest.signed_word \
  BKN.Five.Highest.block_key BKN.Five.Highest.key_card BKN.Five.Highest.present_surjective \
  BKN.Five.Highest.ker_points BKN.Five.Highest.ker_group BKN.Five.Highest.matrix_eval \
  BKN.Five.Highest.matrix_range BKN.Five.Highest.closed_zero BKN.Five.Highest.extend_sum \
  BKN.Five.Highest.closed_mul BKN.Five.Highest.omega_mem BKN.Five.Highest.lift \
  BKN.Five.Highest.omega_injective BKN.Five.Highest.unit_locus BKN.Five.Highest.units_bijective \
  BKN.Five.Highest.underlying BKN.Five.Highest.matrix_counterexample \
  BKN.Five.Binary.actPoly_mul BKN.Five.Binary.kills_center BKN.Five.Binary.pgl_formula \
  BKN.Five.Binary.degree_one BKN.Five.Binary.size BKN.Five.Binary.restriction \
  BKN.Five.Binary.matrix_torus BKN.Five.Binary.torus_eq BKN.Five.Artin.det_exchange \
  BKN.Five.Artin.action_unit BKN.Five.Artin.action_uniformizer BKN.Five.Artin.stable \
  BKN.Five.Artin.fixed_iff BKN.Five.Artin.split BKN.Five.Artin.actual_inverse \
  BKN.Five.Artin.obstruction \
  BKN.Reflection.same_sign BKN.Reflection.StrictOn.surjective BKN.Reflection.StrictOn.mem_image \
  BKN.Reflection.omit_wall BKN.Reflection.signs BKN.TwoFaces.cancel \
  BKN.FirstOrder.clear BKN.FirstOrder.comparison BKN.FirstOrder.product_snd \
  BKN.FirstOrder.det_by_diagonal BKN.FirstOrder.det_deform BKN.FirstOrder.detJet_eq \
  BKN.FirstOrder.det_bound \
  BKN.Five.Split.based BKN.Five.Split.dominant BKN.Five.Split.pairing \
  BKN.Five.Split.unram_character BKN.Five.Split.char_injective BKN.Five.Split.torus_injective \
  BKN.Five.Split.sl_root BKN.Five.Split.sl_coroot BKN.Five.Split.dual_injective \
  BKN.Five.Split.pgl_root BKN.Five.Split.pgl_coroot BKN.Five.Split.nu_torus \
  BKN.Five.Split.grading BKN.Five.Split.trivial_weil BKN.Five.Split.weight_iff \
  BKN.Five.Split.dual_eq BKN.Five.Split.polar_bounds BKN.Five.Split.generators_ok \
  BKN.Five.Split.generator_character BKN.Five.Split.cone_bounds BKN.Five.Split.pointed \
  BKN.Five.Split.closed_cone BKN.Five.Split.invariant BKN.Five.Split.dominant_sum \
  BKN.Five.Split.orbit_generates BKN.Five.Split.real_generates BKN.Five.Split.data_701 \
  BKN.Five.Weil.frob_eq BKN.Five.Weil.all_characters BKN.Five.Weil.unique \
  BKN.Five.Weil.lift_eq BKN.Five.Weil.fixed_eq BKN.Five.Weil.inverse_eq \
  BKN.Five.Spectral.to_absolute BKN.Five.Spectral.to_regular BKN.Five.Spectral.automatic_smooth \
  BKN.Five.Spectral.simultaneous BKN.Five.Spectral.no_inclusion BKN.Five.Spectral.no_unique \
  BKN.Five.Spectral.abelian_case \
  BKN.ComplexShell.unitary BKN.ComplexShell.gammaForces BKN.ComplexShell.avoid \
  BKN.ComplexShell.clear_iff BKN.ComplexShell.gammaLower BKN.ComplexShell.det_iff \
  BKN.ComplexShell.rational_iff BKN.ComplexShell.regular_iff BKN.ComplexShell.finite \
  BKN.ComplexShell.gammaClears BKN.ComplexShell.only BKN.ComplexShell.heightZero \
  BKN.ComplexShell.faceIdeal BKN.Completed.separated BKN.Completed.pivot \
  BKN.Completed.noTorsion BKN.Completed.reflect BKN.Completed.removeTwist \
  BKN.ComplexShell.properMixed BKN.ComplexShell.avoidRows BKN.ComplexShell.sufficient \
  BKN.ComplexShell.compatible BKN.ComplexShell.Cell.lc BKN.ComplexShell.Cell.integral \
  BKN.ComplexShell.specialize BKN.ComplexShell.Ambient.necessary BKN.ComplexShell.Ambient.criterion \
  BKN.Directions.identity BKN.Directions.perturb BKN.Directions.simultaneous \
  BKN.Directions.refineStrict BKN.Directions.viaProjection BKN.Directions.projection_ne \
  BKN.Directions.Apartment.least BKN.Directions.Apartment.drop BKN.Directions.Apartment.limit \
  BKN.Directions.threshold BKN.Directions.Apartment.Layout.Comparison.close BKN.Directions.Apartment.Layout.Comparison.terms \
  BKN.Directions.Apartment.Layout.Comparison.strict BKN.Directions.Ranks.all BKN.ComplexShell.sameGamma \
  BKN.ComplexShell.uniformLC BKN.ComplexShell.Model.first_eq BKN.ComplexShell.Model.product \
  BKN.ComplexShell.Tests.criterion BKN.ComplexShell.Tests.ofDiagonal BKN.ComplexShell.Tests.ofGamma \
  BKN.Poles.Rows.violates BKN.Poles.Rows.iff_tests BKN.Poles.Rows.criterion \
  BKN.Poles.Rows.tail BKN.Poles.Rows.eventual_criterion BKN.Five.Line.disc_lc \
  BKN.Five.Line.disc_cc BKN.Five.Line.obstruction BKN.Five.Line.no_twist \
  BKN.Five.Local.nearby BKN.Five.Local.exists_frob BKN.Five.Local.irreducible \
  BKN.Five.Local.comm_inertia BKN.Five.Local.onto BKN.Five.Local.continuous_quotient \
  BKN.Five.Local.commutation BKN.Five.Local.Standard.dimension BKN.Five.Local.Standard.smooth \
  BKN.Five.Local.Standard.finite_image BKN.Five.Local.Standard.grading BKN.Five.Local.Standard.restriction \
  BKN.Five.Local.Standard.irreducible BKN.Five.Local.Standard.vanish BKN.Five.Local.Standard.determinant \
  BKN.Five.Local.Standard.constant_one BKN.Five.Local.Standard.disc_fails BKN.Five.Local.Standard.counterexample \
  BKN.Modes.recover BKN.Modes.lower BKN.Modes.upper \
  BKN.Five.Line.uniform_iff BKN.Five.Line.finite_angles BKN.Five.Line.on_class \
  BKN.Five.Line.valid BKN.Five.Line.shells BKN.Five.Line.detect \
  BKN.Five.Line.lower_support BKN.Five.Line.unit_compact BKN.Five.Line.compact_uniform \
  BKN.Five.Line.reg_compact BKN.Five.Line.Reg.combine BKN.Five.Line.schwartz_compact \
  BKN.Five.Line.unit_iff_compact BKN.Five.Line.correction BKN.Five.Line.locality \
  BKN.Five.Line.pointwise_bound BKN.Five.Line.rapid_of_bound BKN.Five.Line.automatic \
  BKN.Five.Line.schwartz_iff BKN.Five.Line.int_input BKN.Five.Line.match_only \
  BKN.Five.Line.disc_test_iff BKN.Five.Line.disc_suffices BKN.Five.Line.twist_iff \
  BKN.Five.Line.exists_twist_iff_positive_degree BKN.Five.Line.Reg.full BKN.Five.Line.FullReg.reg \
  BKN.Five.Line.full_iff BKN.Five.Line.full_locality BKN.Five.Line.full_twist \
  BKN.Five.Line.full_exists BKN.Five.Local.Standard.classification BKN.Five.Local.Standard.affine_test \
  BKN.Five.Local.Standard.no_disc BKN.Five.Local.Standard.verdict \
  BKN.Five.Local.Artin.root_iff BKN.Five.Local.Artin.generate BKN.Five.Local.Artin.simple_unit \
  BKN.Five.Local.Artin.simple_classification BKN.Five.Local.Artin.simple_no_twist BKN.Five.Local.Artin.coherent \
  BKN.Five.Local.Artin.criterion BKN.Five.Local.Artin.artin_twist BKN.Five.Local.Artin.artin_locality \
  BKN.Five.Local.Artin.simple_both BKN.Five.Local.infinite_z BKN.Five.Local.power_mul \
  BKN.Five.Local.power_inertia BKN.Five.Local.power_geometric BKN.Five.Local.on_fifth \
  BKN.Five.Local.norm_unit BKN.Five.Local.Artin.valuation BKN.Five.Local.Artin.compatibility \
  BKN.Five.Local.Artin.locality BKN.Five.Local.Artin.line_test BKN.Five.Local.Artin.twist_characterization \
  BKN.Five.Local.Standard.actual_space BKN.Five.Local.Standard.actual_conclusions BKN.Five.Local.Standard.actual_obstruction \
  BKN.Five.Line.positive_tail BKN.Five.Line.eventually_iff BKN.Five.Line.sum_eval \
  BKN.Five.Line.shift_eval BKN.Five.Line.FullReg.convergence BKN.Five.Line.S2.full \
  BKN.Five.Line.spectral_iff BKN.Five.Line.spectral_locality BKN.Five.Line.spectral_twist \
  BKN.Five.Line.Admissible.finite_dim BKN.Five.Line.Admissible.character BKN.Five.Line.ActsBy.unique \
  BKN.Five.Line.Admissible.one BKN.Five.Line.scalar_admissible BKN.Five.Line.zeta_eq \
  BKN.Five.Line.FullReg.matrices BKN.Five.Line.MatrixTests.spectral BKN.Five.Line.matrix_iff \
  BKN.Five.Line.matrix_locality BKN.Five.Line.matrix_twist BKN.Five.Toric.dual_one \
  BKN.Five.Toric.bijective BKN.Five.Toric.model_embed BKN.Five.Toric.normal \
  BKN.Five.Toric.domain BKN.Five.Toric.embedding_mul BKN.Five.Toric.units \
  BKN.Five.Toric.inclusion_iff BKN.Five.Toric.local_iff BKN.Five.Toric.product_character \
  BKN.Five.Toric.injective BKN.Five.Toric.continuous_embed BKN.Five.Local.Graded.parameter \
  BKN.Five.Local.Graded.weight_one BKN.Five.Local.Graded.classification BKN.Five.Local.Graded.locality \
  BKN.Five.Local.Graded.criterion BKN.Five.Local.Graded.no_twist BKN.Five.Local.Graded.single_failure \
  BKN.Five.Local.Standard.cubic BKN.Five.Local.Standard.negative
sha256sum *.lean lean-toolchain verify.sh ../lean/{Bounds,Euler,Shells,Count,Anchored,Separated,LayerTest,ExponentTower,WeightPass,LocalFactors,Multiplicities,FaceSpan,StringRatio,FaceCriterion,Semisimple,PoleFilters}.lean
