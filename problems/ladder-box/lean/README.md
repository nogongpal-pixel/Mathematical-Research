# Lean verification of the ladder box

[Manuscript](../ladder.pdf) · [Proof guide](../README.md) · [Exact theorem statements](statements.txt) · [Replay log](replay.txt)

The project proves **(A.3)–(A.6)** of [Cesinger et al., Appendix A](https://arxiv.org/pdf/2611.39615v1#page=7) for every fixed positive loop count and every real $x>0$. It also proves the complex expansion in equation (1) of the [manuscript](../ladder.pdf) and the coefficientwise generating function in (20) of the source preprint. See the [statements as printed by Lean](statements.txt) and [kernel log](replay.txt).

## Main statements

All names below are relative to `LadderBox`. For the integral, $N=n+1$ is the loop count, $q=-\varepsilon$ and $C_N=4^N/(N!)^2$. The one-loop case is $n=0$.

| Theorem | What it establishes |
| --- | --- |
| [`Ordered.appendix_A3_A6`](LadderBox/Appendix.lean) | The four coefficients in the original $\varepsilon$ convention, with factorials, $H_{-1,0,0}(x)$, $\log(1+x)$ and $\log x$. After multiplying by $\varepsilon^{2N}$ the error is $O(\varepsilon^4)$ as $\varepsilon\uparrow0$. |
| [`Ordered.equation_one`](LadderBox/Laurent.lean) | For complex $q$ in a sufficiently small right half-disk, $q^{2N}B^{(N)}(x)/C_N$ equals the displayed cubic plus $q^4g(q)$, where $g$ is analytic at zero. The expression on the right gives the holomorphic continuation. |
| [`Ordered.four_coefficients`](LadderBox/Main.lean) | The positive real $q$ estimate with the closed fourth coefficient, directly from the integral. |
| [`BesselFormal.all_loops`](LadderBox/Appendix.lean) | In `PowerSeries ℝ`, the coefficient of each $y^N$ in the difference between the rescaled Schwinger series and the Bessel expression is $O(\varepsilon^4)$. This includes $N=0$. |

The starting definition is the positive Schwinger representation in Section 1. [OrderedBox](LadderBox/OrderedBox.lean) and [Strip](LadderBox/Strip.lean) include the physical prefactor. [Piece](LadderBox/Piece.lean) identifies the real integral with the averaged sectors. [BoxStrip](LadderBox/BoxStrip.lean) proves holomorphy in the strip $0<\Re q<1/(2N)$ and continuation after removing the pole. The project takes the parametric prescription as given. It makes no claim about deriving it from integration in nonintegral momentum dimension or summing the loop series analytically.

## How the fourth coefficient follows

[Fourth](LadderBox/Fourth.lean) reduces the cubic coefficient to a boundary integral identity. Its two sides are defined independently. The left side comes from the actual sector integrals and the right side from the closed formula. [Main](LadderBox/Main.lean) proves the identity via three steps.

1. [SingleGamma](LadderBox/SingleGamma.lean) evaluates each one-gap term, including the logarithmic score. [DoubleEvaluation](LadderBox/DoubleEvaluation.lean) proves integrability and evaluates all 17 two-gap site labels. These labels account for 12 distinct weights, including repeated sites and ties.
2. [CubicValues](LadderBox/CubicValues.lean) supplies seven scalar identities for the same values used in these evaluations. [BoundaryRows](LadderBox/BoundaryRows.lean) sums the contributions and [RowReduction](LadderBox/RowReduction.lean) reduces the result to the required closed expression.
3. `Ordered.boundary_identity` and `Ordered.fourth_iff_boundary` give the expansion with the fourth coefficient. [ComplexLaurent](LadderBox/ComplexLaurent.lean) uses analyticity and the real-axis bound to factor the remainder. [Harmonic](LadderBox/Harmonic.lean) proves $H(x)=H_{-1,0,0}(x)+3\zeta(2)\log(1+x)$ for direct comparison with (A.6).

## Proof map

| Paper | Selected files | Result |
| --- | --- | --- |
| §1 | [CurrentIntegral](LadderBox/CurrentIntegral.lean), [CurrentJacobian](LadderBox/CurrentJacobian.lean), [OrderedBox](LadderBox/OrderedBox.lean), [LogIntegral](LadderBox/LogIntegral.lean) | Schwinger integrand, determinant, coordinate changes and normalization |
| §2 | [Partition](LadderBox/Partition.lean), [LogCoreSector](LadderBox/LogCoreSector.lean), [GapSubstitution](LadderBox/GapSubstitution.lean) | Sorting, exponential spacings, exact sector change of variables |
| §3 | [SectorIntegral](LadderBox/SectorIntegral.lean), [FaceTaylor](LadderBox/FaceTaylor.lean), [Differentiate](LadderBox/Differentiate.lean) | Integrated bounds, analytic continuation, derivatives and a fourth-order error for three or more active gaps |
| §3 | [SingletonRatio](LadderBox/SingletonRatio.lean), [PairSupport](LadderBox/PairSupport.lean), [PairMixed](LadderBox/PairMixed.lean) | Single-gap coefficients, classification of supports of size two, vanishing outside the classified pairs |
| §4 | [ScalarZeta](LadderBox/ScalarZeta.lean), [OneGap](LadderBox/OneGap.lean), [SingleEvaluation](LadderBox/SingleEvaluation.lean) | Scalar inversion, exponential ratios, integration of every second-order row |
| §4 | [GammaMoments](LadderBox/GammaMoments.lean), [LogCubic](LadderBox/LogCubic.lean) | Centered log moments and selected logarithmic integrals |
| §4 | [Score](LadderBox/Score.lean), [ScoreTest](LadderBox/ScoreTest.lean) | Frullani integral, density difference, absolute bound and interchange for affine logarithmic tests |
| §5 | [DoubleBoundary](LadderBox/DoubleBoundary.lean), [Quadrant](LadderBox/Quadrant.lean), [Outer](LadderBox/Outer.lean) | Iterated scalar integrals and identification of the function $H(x)$ |
| §6 | [Quadratic](LadderBox/Quadratic.lean), [CubicAverage](LadderBox/CubicAverage.lean), [SingletonRates](LadderBox/SingletonRates.lean), [PairRates](LadderBox/PairRates.lean) | All-loop binomial averages, including the 13 singleton and 12 pair weight formulas |
| §§4–5 | [ScoreProjection](LadderBox/ScoreProjection.lean), [OffDiagonal](LadderBox/OffDiagonal.lean), [FoldAverage](LadderBox/FoldAverage.lean), [ReflectRows](LadderBox/ReflectRows.lean) | Score reduction, shared ratios, crossed integrals and reflection |
| §7 | [Bessel](LadderBox/Bessel.lean), [GeneratingFunction](LadderBox/GeneratingFunction.lean), [FormalBessel](LadderBox/FormalBessel.lean) | Bessel convolutions, Gamma normalization and formal substitution |

## Reproduce the check

With Elan installed, run these commands from the directory containing this README. The toolchain selects Lean 4.24.0. The manifest pins mathlib at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.

```sh
lake exe cache get
lake build LadderBox
lake env lean -j1 --trust=0 Statements.lean
lake env lean -j1 --trust=0 --run Replay.lean
```

The [recorded output](replay.txt) covers **3,977 declarations in 153 modules**. These totals include definitions, generated declarations and the root import module.

[Replay.lean](Replay.lean) creates a fresh environment containing the external dependencies. It checks that no project module has been preloaded, replays the local declarations in dependency order, checks that the principal theorems exist, and inspects the transitive axioms. It rejects added axioms, unsafe or partial project declarations, and any axiom outside `propext`, `Classical.choice` and `Quot.sound`. The kernel replay covers this project. Lean and mathlib are preloaded. The [Python checks](../checks) are independent of all the proofs.
