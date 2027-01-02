# Central twists and locality for Schwartz spaces on L-monoids

**Model ID:** GPT-6 (exact ID unavailable)

[Article PDF](central-twists.pdf) · [Single-file LaTeX source](main.tex) · [Proof and kernel review](../Review.md) · [Hsu and Yao v2](https://arxiv.org/abs/2607.28507v2)

This 130-page English research draft uses the AMS article class. The bibliography is embedded in the source. For an arXiv source archive, place only `main.tex` at its root. No external figures, bibliography processor or shell escape are needed.

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

The manuscript lists Jeongmu Ryu as author. There has been no arXiv submission or external refereeing. The identifiers of the two Lean replays and their exact mathematical scope are in §8. The article links to the [source revision used for those replays](https://github.com/nogongpal-pixel/Mathematical-Research/tree/deab70f2d16238f1667cb8879ff085e8bb5c444b/problems/bkn-hsu-yao).

| Where to look | Result |
| --- | --- |
| §§1–3 | Necessary vertex condition and the reducible counterexample to the proposed central twist. |
| §4 | Spherical denominator for a weight polytope. The criterion for all compact tests uses locality. |
| §5 | Conditional descent with one ambient test and denominator, separation by actual supports, reduction to a discrete-series pairing, and the maximal proper support case. |
| §6 | General linear Jacquet calculation, residual quotient under parameter compatibility, the torus multiplicity test, the fixed Springer fiber argument and a sufficient condition using graph closures of image spaces. |
| §7 | Direct proof of torus locality, including nonsplit tori with the usual torus correspondence. |
| §8 | The five highest weight modules, normality and units of the 61-entry matrix monoid, projective action, integral dual root data, Weyl orbits, transport of the determinant under reciprocity, arbitrary additional spectral rows, the conditional coefficient criterion in §8.11, the cubic example in §8.12, the individual pole criterion in §8.13 and replay counts. |
| Appendix A | Conditional pairing on arbitrary-rank faces in the unramified principal block. §A.6 allows a bounded Weil action. §A.7 applies the fixed-test theorem. |
| Appendix B | Conditional extension to ramified principal blocks. With §5, this covers the tests in split semisimple rank at most two under the listed hypotheses. |
| Appendix C | A change of the product parameter assignment preserving the restricted axioms and (LLC7) for the chosen datum. This tests the assumptions only. |
| Appendix D | A direct transfer of formal operator series on nilpotent cones. Corollary D.4 needs the analytic block comparisons of §D.5. |
| Appendix E | [Bernstein center recurrence](../Bernstein.md) giving (A) over the ground field in all relative ranks, with the stated standard inputs. |
| Appendix F | [Corank two](../CorankTwo.md), including a first derivative in the nonsplit length-two case. Corollary F.3 covers split rank at most two without the principal-block hypothesis under infinitesimal parameter compatibility. Corollary M.5 removes the geometric block hypothesis in rank three. |
| Appendix G | [Classical groups](../Classical.md) with a grading torus. Theorem G.1 covers the sign conditions (C) and (C′), including families of unbounded support corank. |
| Appendix H | Theorem H.1 derives support and stability in arbitrary relative rank. Corollary H.2 gives a criterion in terms of compact degree slices. |
| Appendix I | Theorem I.1 treats the residual quotient over all nonarchimedean local fields. Under (I) and temperedness it identifies (Q) with equality (E) of inverse factors. |
| Appendix J | Placement by minimization in arbitrary corank. Theorem J.1 and Corollary J.2 cover simple Jacquet constituents under infinitesimal compatibility. Theorem J.3 covers the actual module for regular support. |
| Appendix K | Proposition K.3 proves irreducibility when the stabilizer lies in the face Levi. Theorem K.5 treats support without rank-one Plancherel zeros. |
| Appendix L | Theorem L.1 controls submodules of regular induction by projecting the exponent onto an intersection of half-spaces. The Jacquet module in the face Levi may have extensions. |
| Appendix M | Theorem M.1 locates nonsplit jets for a single stabilizing reflection. Theorem M.3 treats the actual module under (M.1). Corollary M.5 covers split semisimple rank at most three with the stated parameter, harmonic analysis and residual quotient inputs. |
| Appendix N | Theorem N.1 gives the pairing on actual Jacquet modules of arbitrary relative rank using (I). Lemmas N.3–N.8 treat exponent filtrations, detection on formal families and lifting. |
| Appendix O | Theorem O.1 proves the equivalence between locality and (E) on all faces under the stated inputs. Lemma O.2 gives the rational chart, and Corollary O.4 specializes to Li-Huerta's parameters in positive characteristic and the usual inner general linear parameters in characteristic zero. |
| Appendix P | Characteristic zero applications, transport of bounded lifts through central isogenies, and the character comparison on a quotient torus. Corollary P.5 includes split symplectic, symplectic similitude and type G₂ factors for the specified assignments. |
| Appendix Q | Theorem Q.1 treats a two-dimensional irreducible L-representation with finite Weil image. Theorem Q.2 gives the exact criterion for any torus. Proposition Q.4 extends the split spherical criterion to bounded Weil actions. |
| Appendix R | An exact criterion for sequences of finite dimensional span. Proposition R.3 changes a product assignment on compact factors to test the strength of the axioms. |
| Appendix S | Theorem S.1 characterizes twists on the affine line and proves locality by a compact correction. Corollary S.2 identifies the entire space for the cubic example. Proposition S.3 computes the quotient by compact tests. |
| Appendix T | Proposition T.1 gives the eigenvector test. A separate [kernel replay](../adic/negative.txt) checks the negation of universal existence on the explicit rank-one class. See the [guide](../Cubic.md) for reproducibility and the distinction between this calculation and local class field theory. |

For locality read §5, then Appendices E, H, I, N and O. Appendix P gives applications. The general statement uses semisimple compatibilities beyond the short list in Hsu–Yao §2.9. Taïbi, Conjecture 6.1(3), (4) and (10), describes the relevant standard properties. The paper does not construct the general tempered local Langlands correspondence. In [FaceCriterion](../lean/FaceCriterion.lean) the coefficient criterion combines detection, interpolation and expansion data. [EuclideanCriterion](../adic/EuclideanCriterion.lean) specializes it to complex shell integrals, clopen multipliers and real Euclidean apartments. The construction of these data in Appendices N and O is a written argument. End-to-end Lean verification of general locality is incomplete. The negative theorem on the affine line has no parameters left to supply. Its comparison with the general terminology is given in Appendices S and T.
