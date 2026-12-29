# The exponential growth of quarter-turn symmetric n-queens configurations

**Jeongmu Ryu** · Research draft · 29 December 2026

[한국어 해설](README.ko.md) · [Paper, 11 pages](proof.pdf) · [LaTeX](main.tex) · [Lean proof](lean/Main.lean) · [Kernel replay](lean/verification.txt) · [Complete ZIP](n-queens-growth.zip)

## From existence to counting

The [preceding note](https://github.com/nogongpal-pixel/Mathematical-Research/tree/main/problems/n-queens-universal) treats existence. This paper addresses [Hexagon 2612.08091v1, Problem 18(2), p. 38](https://hexagonmath.org/pdf/2612.08091v1#page=38). Let $a(n)$ count placements of $n$ mutually nonattacking queens on a labelled $n\times n$ board that are fixed by a quarter turn. Write $k=\lfloor n/4\rfloor$ and $B(n)=a(n)/2^k$.

For $n=4k$ and $n=4k+1$, the two counts have the following normalized root limits as $k\to\infty$.

$$
\frac{a(n)^{1/k}}{n}\to\Lambda,\qquad
\frac{B(n)^{1/k}}{n}\to\frac{\Lambda}{2},\qquad
\frac{13}{100}<\Lambda<\frac{249}{1250}.
$$

The same constant works for both residues. Equation (1) defines it by a supremum over finite rational grids. On the other two residues both counts vanish. The growth statement allows a multiplicative error of $\exp(o(k))$.

## Proof and scope

- [Theorem 1](proof.pdf#page=1) gives the grid result. [Main.lean](lean/Main.lean) proves `quarter_turn_growth` using rational intervals of arbitrarily small width. [GridPrecision.lean](lean/GridPrecision.lean) handles both board sizes simultaneously. The [full replay](lean/verification.txt) covers 1,011 named results, including conditional ones. The [focused replay](replay.txt) covers five results and their dependencies.
- [Corollary 5](proof.pdf#page=9) uses Simkin's results to identify $\Lambda$ with $e^{-\alpha}$. The separate Lean theorem `grid_comparison` assumes the ordinary root law `OrdinaryRoots Below Above`. The grid result is independent of that assumption. [Section 10](proof.pdf#page=10) explains the correspondence and the differences between the proofs.
- [Small orders](counts.csv) compare direct enumeration with a matching count. At order 20 the two counts are 480 and 15. Each of the five pairs has two independent orientations, giving $480=2^5\cdot15$.

## Reproduce

From the repository root run `bash problems/check.sh n-queens-growth`. From this directory or the extracted complete ZIP run `bash lean/check.sh`. The checker uses Python 3.10+, Bash and Lean 4.19.0 with its standard library. It checks the paper's examples and then builds the proof in a temporary directory for kernel replay.

| Separate download | Instructions |
| --- | --- |
| [Manuscript source](Hexagon-source.zip) | Run `pdflatex main.tex` twice. |
| [Lean source and verification record](QueensFormal-v3.zip) | Inside the extracted `QueensFormal` directory run `python3 check.py`. In the repository these same files are under `lean/`. |

Jeongmu Ryu requested the investigation. OpenAI Codex developed the mathematical arguments and produced the paper, formalization and checks. See the [literature comparison](Sources.md) for search coverage and limitations. Independent peer review and priority have not been established.
