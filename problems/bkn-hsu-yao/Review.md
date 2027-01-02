# Proof and replay review

**Model ID:** GPT-6 (exact ID unavailable)

## Checkpoint

The initial proof snapshot is [6e62189](https://github.com/nogongpal-pixel/Mathematical-Research/tree/6e6218925fbb435234959a0630fa91cc28bd5c76/problems/bkn-hsu-yao). The next stage builds on repository revision 4ec3747. The source contract is [TARGET.md](TARGET.md). The scope here is Hsu–Yao 2607.28507v2. The named Getz et al. conjecture with the same number concerns a different question. The research is a draft. No external peer review or priority check is claimed.

The [article](paper/main.tex) uses the [Lean checkpoint 1b9e127](https://github.com/nogongpal-pixel/Mathematical-Research/tree/1b9e12760f8484c4fd3ad7b5e683c0aa1e542ed2/problems/bkn-hsu-yao). Its first replay checks 26 roots with 727 declarations and no axioms. The second checks 78 roots with 40,055 declarations and the three standard axioms listed below. Both counts include dependencies. The two closures overlap.

## What was checked

The central-twist argument was reconstructed from the dual weights, normal monoid construction, shell integrals and Laurent support. A separate model review checked the calculation against HY §§2.3–2.4, 2.9–2.10, 4.3 and 7. The two sign conventions for Iwasawa coordinates agree after the change of unipotent variables. The two extremal exponents are primitive because their degree is one. Their multiplicities are each one even though the central weight occurs twice. The proof uses the exact minimal torus test and ordinary torus local factors. It does not infer failure from the mere presence of two different highest weights.

The rank-one, product and spherical arguments received separate model review with the external inputs in the files. In particular, the rank-one proof loses a congruence level in the Fourier support estimate, the product proof uses a single Laurent variable for flatness, and the spherical proof uses stabilizer weights on chamber walls. The character-cut calculation and explicit shell sum received a second comparison to the Lean types. The final scalar-test reduction was self-reviewed. These reviews are mathematical checks by AI agents in the same session. They cannot certify a claim beyond the formal statements.

The primary HY and Haines–Kottwitz–Prasad sources were checked from the versioned PDFs. The SHA-256 for HY is in TARGET.md and the one for Haines–Kottwitz–Prasad is in [Spherical.md](Spherical.md). Neither source PDF is redistributed. Results cited as analytic inputs were used at their stated scope and have not been re-proved here.

## First kernel replay

Run `bash lean/verify.sh` with Lean 4.24.0. The script compiles into a fresh directory, with warnings treated as errors. The last lines of [verification.txt](lean/verification.txt) give source hashes. The roots of the replay are the explicit theorem arguments in [verify.sh](lean/verify.sh). The closure includes used declarations from Init. It excludes unreferenced declarations and the metaprogram conducting the replay. No project axioms or standard logical axioms occur in this closure. There is no reliance on testing finitely many values of the degree.

As a negative control, in a disposable copy the proof term of `BKN.Scalars.unitVolume` was replaced in the replay table by the numeral zero. Replay exited with status 1 and a kernel declaration type mismatch at exactly that theorem. The checked source contains no such replacement.

| Statement | Formal input and conclusion | External bridge |
| --- | --- | --- |
| `BKN.Scalars.twoRays` | Operations satisfying the listed scalar laws and commutation. For the explicit shell sum neither the original nor the eight-factor product has bounded central degree. | Identify the test integral with the sum over complex scalars, derive the two local factors, use uniqueness of Laurent coefficients. |
| `BKN.Scalars.noTwist` | An abstract volume and a nonnegative-sector coefficient formula suffice for the same obstruction. | This alternative abstract statement assumes the expansion. The preceding theorem eliminates that assumption for the explicit sum. |
| `BKN.Pivot.Difference.pivot` | Row-wise finite support after the specified factors implies eventual vanishing of the indicated finite differences in each row. | Mellin inversion, the polynomial description, uniformity over compact levels and recovery from row integrals. |
| `BKN.Slice.Coeff.preserve` | For an array with lower-bounded height, finite support after the source factors implies finite support after cutting one row and using the target factors. The zero-height factors must agree. | Interpret the arrays, the height and the coefficient shifts in the actual local factors and the cut integral. |

The algebraic part of Lemma 6.3 is [Jet.lean](lean/Jet.lean), theorem `BKN.Jet.Extraction.clear`. Lists are in ascending degree. Polynomial equality is pointwise equality of all coefficients with zero padding. The proof handles convolution, passing a linear functional through scalar convolution, and the resulting tail bound. The ring laws are structure fields. The application shifts the lower bound to positive indices so that saturated predecessor sends all earlier indices to a zero entry. Local parameters, their jets and the divisibility comparison of Proposition 6.4 are mathematical inputs.

## Second kernel replay

The additional check in [adic/verify.sh](adic/verify.sh) is separate from the zero-axiom replay. It uses Lean 4.24.0 with Mathlib at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. All local dependencies are compiled to a new temporary directory. [ReplayHaar.lean](adic/ReplayHaar.lean) reads the transitive declaration closure of the explicitly named roots. It reconstructs inductive blocks, checks declarations through the kernel's `addDeclCore` in a fresh environment at trust level zero and compares the results against the source declarations. This direct interface preserves the module-qualified private names of Mathlib declarations. The verifier rejects partial or unsafe declarations and all axiom names except `propext`, `Classical.choice` and `Quot.sound`. These three occur. The metaprogram running the check is outside the mathematical closure. The hashes and roots are listed in [the log](adic/verification.txt).

A negative control in a separate file replaced the proof of `BKN.Five.noFiniteSupport` by the numeral zero at insertion. The kernel rejected that theorem with a declaration type mismatch and exit code 1. The shipped code uses the original proof.

The first two tables here record intermediate theorem boundaries. The final table records how the later modules discharge several of those inputs.

| Formal result | Exact coverage | What is external |
| --- | --- | --- |
| `BKN.Five.boxCriterion` | At any central coordinate of norm $5^{-d}$, $d\ge0$, membership in the ambient integral box is equivalent to the entry inequalities with $2i+j\le 2d$. | Construction and finiteness of the normalization of the monoid. |
| `BKN.Five.cancellation` and `integral_eq` | Actual group characters, matrix samples, additive Haar measure on $\mathbb Q_5^2$ and reduction to the complex scalar times an indicator integral. | Integration over the group by Iwasawa coordinates and the normalized compact-picture pairing. |
| `BKN.Five.signedSum` and `noTorusTest` | All signed torus indices, the eight-factor product, a Laurent polynomial with arbitrary integer exponents and equality of convergent sums near zero. | Local class field theory and identification of the actual inverse factors. |
| `BKN.Five.fails` and `witness` | A particular compact open in the ambient coordinate space fails the explicitly defined test `Passes` for every multiplicative character of the group. | The implication from (S2) on the normalized monoid to this necessary test. See the [comparison](CentralTwist.md#from-s2-to-the-machine-checked-test). |
| `BKN.Locality.unitaryTail` | The Baire uniformity argument for continuous functions with Laurent coordinate slices on any finite unitary torus. | Producing these functions and proving pointwise eventual vanishing from the Jacquet calculation. |

| Additional formal result | Exact coverage | What is external |
| --- | --- | --- |
| `BKN.Five.circleFails` | Ruling out a common polynomial with unitary auxiliary parameters only. | The representation-theoretic integral and the local factor identification. |
| `BKN.Five.finiteModelWitness` | Compact clopen preimage on a closed model with coordinatewise monic equations and a lift of the group. | Existence of those data for the normalized monoid. |
| `BKN.Five.unfoldZeta`, `failsZeta`, `groupWitness` | Compact averaging, the explicit group test for every character, and the simultaneous witness on such a model. | The group measure identity `Iwasawa`, its measure hypotheses, and the implication from the HY definitions to `ZetaCondition`. |

### Explicit model and minimal Levi test

| Final component | Exact coverage |
| --- | --- |
| [Decomposition](adic/Decomposition.lean), [Rect](adic/Rect.lean), [Cosets](adic/Cosets.lean) | Construct right compact orbits from representatives with arbitrary signed indices. Compare integrals over countably many cosets to additive integrals by computing every parameter fiber volume. |
| [GroupHaar](adic/GroupHaar.lean), [Iwasawa](adic/Iwasawa.lean), [Canonical](adic/Canonical.lean) | Prove compactness and openness of the subgroup, construct both Haar measures and prove the formula for all right-invariant integrable functions in the stated support range. The theorem `haarIwasawa` has no free measure parameters. |
| [ScalarTest](adic/ScalarTest.lean) | Derive joint absolute integrability from scalar integrability at a rotated positive parameter, using invariance before the compact average. |
| [NormalModel](adic/NormalModel.lean) | Construct a space from all polynomial relations of integral regular functions on the group. Supply the closed model, monic equations and group lift internally. Verify the specified compact test on that space. |
| [Induced](adic/Induced.lean) and [Tate](adic/Tate.lean) | Verify normalized triangular covariance, constant compact restrictions, local constancy and the dual pairing. Construct the unitary datum for every smooth twist and evaluate the product of rank-one Tate factors on the two even weight lists. |
| [MinimalLevi](adic/MinimalLevi.lean) | Theorem `noCentralInclusion` excludes all smooth twists for the test space defined there, without hypotheses. `noCentralInclusion_of_tests` transfers this to a space satisfying these tests. Both are kernel replay roots. |

The intermediate result has type `¬ ∃ χ : Character, SmoothTwist χ ∧ ∀ f : normalModel → ℂ, CompactTest f → MinimalLevi (twist χ (f ∘ normalMap))`. A model, integral formula and test vectors are all constructed in the proof.

## From the five blocks to the Borel obstruction

[Symmetric.lean](adic/Symmetric.lean) proves `BKN.Five.HY.counterexample` with no input hypotheses. The claim includes the following assertions.

* The coordinate algebra generated by tensor entries for every dominant exponent pairing nonnegatively with the weight lists equals the algebra of the five blocks, using the symmetric coefficient on the last block. [DualCone](adic/DualCone.lean) supplies the generation proof. Symmetric and alternating coefficients recover arbitrary tensor entries by division by two.
* The algebra of group functions is a domain by interpolation in [Domain](adic/Domain.lean). Four polynomial charts in [Charts](adic/Charts.lean) prove integral closedness. [Normalization](adic/Normalization.lean) proves that the group fraction field is a fraction field of the block algebra and that `normalRing` is its full integral closure. [AlgebraPoints](adic/AlgebraPoints.lean) proves the homeomorphism with the polynomial presentation and identifies the group as the open locus where z is nonzero.
* [CompactPicture](adic/CompactPicture.lean) constructs the extension from the compact vectors and proves choice independence for the admissible families. [Cone](adic/Cone.lean) uses only (C2) on each cone. [Spectral](adic/Spectral.lean) specializes the two independent cone tests to the required integral identity. [Weights](adic/Weights.lean) gives the homogeneous coefficient-space equivalence, substitution and determinant on unit invariants. [Counterexample](adic/Counterexample.lean) uses a product of all three torus coordinates in the datum and uniformizer evaluation. It derives `MinimalLevi` from the two Borel tests, then proves `single_counterexample` and `no_twist`.

## Scope of the locality arguments

The argument in [GL3.md](GL3.md) treats the matrix entry in [Reduction.md](Reduction.md) at arbitrary compact level under its named inputs. [SymmetricPowers.md](SymmetricPowers.md) gives a pivot induction for the indicated family in higher dimensions. [Asymptotics.md](Asymptotics.md) gives a different sufficient criterion. It is important that the conjugation and parabolic orientations match. We take the dual Bernstein operator on the inverted function, require bounded support for every relevant parabolic, and use the filtration version of the geometric lemma. The semisimplified version by itself does not control extensions. The [Jacquet comparison](Jacquet.md) proves divisibility for general linear groups via the ordered segments. The [type-A extension](TypeA.md) uses a specified projection of general linear parameters. These arguments received model review of the orientation, support bound, splitting and character interpolation. They retain the cited external dependencies.

## Fixed-test descent and the scope of the new checks

Theorems 5.5 and 5.6 keep the original inverse polynomial throughout the descent. The compact pieces, shifted sums, and reduction in the dimension of the face are checked by BKN.Anchored.Ops.descend. Its inputs explicitly require the cut decomposition and the unmultiplied pairings. BKN.Anchored.expose covers weights and negative simple coroots in a single finite list. Each second-stage signed height is represented as a difference of naturals. These are algebraic checks. They do not construct boundary charts or normalized Jacquet modules.

BKN.Strings.order and BKN.Strings.multiplicity handle one orbit modulo powers of q, translated so the first index is positive. The list hypotheses encode equality of all semisimple multiplicities and a common minimal center for face strings. They need no common ordering of the two lists. The link to actual parameters in Proposition 5.7 uses temperedness and the stated compatibility. BKN.Inertia.tame and BKN.Inertia.Scalars.change check the finite exponent calculation and shell tails in Appendix C. The latter assumes the reversing action with negative sign, constant shell amplitudes and a nonzero double of the second amplitude.

For Appendix B the sources checked include Solleveld, arXiv:2005.07899v3, Proposition 4.1, §9 and correction (A.2), and arXiv:2304.06418v3, §§1–2, before Lemma 3.5, after Theorem 5.4 and Remark 5.5. The PDF SHA-256 values are 7c4393bbc9b4ec5f39e6b46d78bb255c3450cb3cbf623d60fcd0c4a6218bbd5e and 84c3c742ba6f4a561c3c03ad48ac9f157e0460f6bd3940a1ba86505aa9e19a55, respectively. One must induce the generator from the opposite Borel to obtain the chosen Jacquet functor. The convention was separately checked, as were generic irreducibility, the finite-lattice cover argument and the ambient denominator. The geometric realization and tempered standard-space hypotheses remain external. The projector construction and change of parameters in Appendix C received a separate model check. Ordinary product parameters are not changed anywhere else in the article.

## Remaining obligations

For 1.6, §8 compares the specialized definitions with HY. The kernel checks the integral closure of the specific algebra and the Borel obstruction on its algebra points. Its interpretation in the language of the general conjecture uses the split root datum, the highest-weight realization in HY (7.0.1), density of the split big cell, finiteness of algebraic normalization, and the standard split torus correspondence with the normalized compact-picture convention. This comparison remains written. The full spectral definition for arbitrary groups is not part of the Lean development. The counterexample uses a reducible representation, as allowed by (G).

For 1.5, (J) may now be replaced by the discrete pairing on the original inducing Levi under the other assumptions in §5. See [Induction](Induction.md), [Discrete](Discrete.md), [Principal](Principal.md) and [Relative](Relative.md). Under the stated inputs the maximal-support and toral comparisons exhaust split semisimple rank at most two. In higher rank, nontoral supports of corank at least two are not handled in general. [Quotient.md](Quotient.md) verifies (Q) under its parameter assumptions. The [regular G₂ example](G2regular.md) excludes (J) even on a face with trivial stabilizer. Under the stated parameter hypothesis the determinant cancels the double pole. [Springer.md](Springer.md), [HeckeRankOne.md](HeckeRankOne.md) and [Coupled.md](Coupled.md) give comparisons under the stated geometric and block hypotheses. The graph calculation in §6 of the article is a sufficient test. Its global numerator lifting condition is unproved in general. [Lifting](Lifting.md) and Appendix A use larger graphs formed over the Levi Steinberg variety before taking fixed points. The argument assumes the geometric and spectral comparisons listed there. The geometric construction and orbit detection received model review. The theorem `BKN.Strata.Data.assemble` in [Strata](lean/Strata.lean) verifies the induction under its stated map identities and lifting, detection and boundary hypotheses. The individual geometric hypotheses are outside the kernel. In particular the ordinary list of semisimplified Jacquet constituents does not supply a bound in the presence of extensions. Projected parameters for type A are a substantive input. The illustrative alteration of the Steinberg parameter in TypeA.md concerns implications among assumptions and gives no counterexample for the usual correspondence. Beyond tori, the general nonsplit and positive-characteristic cases and an end-to-end Lean proof remain open in this project.
