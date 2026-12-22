# He–Li–Yang · Counting integrable A₃ symbols

Manuscript G · 22 December 2026 · 6 pages

[한국어 해설](README.ko.md) · [PDF](a3.pdf) · [LaTeX](a3.tex) · [arXiv source](a3-arxiv.zip) · [Complete ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/a3-symbols/a3-symbols.zip)

[Main theorem](lean/A3/Main.lean) · [Lean project](lean/) · [Lean and paper ZIP](a3-lean.zip) · [Printed statements](lean/statements.txt) · [Kernel replay](lean/replay.txt)

## Result

He, Li and Yang ask for the dimension of the integrable symbol space on the nine-letter penta-ladder alphabet with only $u,v,w$ in the first slot. Their conjecture follows (2.20) in [JHEP 06 (2021) 119, §2.4](https://doi.org/10.1007/JHEP06(2021)119), or (2.19) in [arXiv v3, p. 16](https://arxiv.org/pdf/2103.02796v3#page=17).

For every integer $k\ge 1$, the dimension over the rational numbers is

$$
d_k=\frac32\,4^{k-1}+2\cdot 3^{k-1}-2^{k-2}.
$$

## Which symbols are counted?

The count includes products. Weight two illustrates how the restrictions affect the dimension.

| Conditions on the $A_3$ alphabet | Dimension at weight two |
| --- | ---: |
| Unrestricted first entry, [Harrington and Spradlin, (3.1)–(3.2)](https://arxiv.org/pdf/1512.07910v2#page=7) | 55 |
| First entry in $\{u,v,w\}$, as in this paper | 11 |
| Same first entry condition plus [He, Li and Yang's adjacency restrictions](https://arxiv.org/pdf/2103.02796v3#page=17) | 8 |

[He, Li, Tang and Yang, (2.14)](https://arxiv.org/pdf/2106.03709v2#page=15) give a related count for two overlapping $A_2$ alphabets with restrictions on the first two entries.

## Two proofs

Sections 2–5 of the manuscript use the Poincaré–Birkhoff–Witt theorem to calculate the Hilbert series of a right-ideal quotient. Section 6 describes a second argument, formalized in Lean, which gives explicit coordinates on the symbol space.

* [The definition](lean/A3/Main.lean) uses the original nine letters and [logarithmic derivatives over the rational function field](lean/A3/Rational.lean).
* [Uniqueness](lean/A3/Unique.lean) and [extension](lean/A3/Extension.lean) give a linear equivalence with the space of rational-valued functions on a finite set of normal words.
* [Counting the words](lean/A3/Dimension.lean) gives the dimension in all positive weights. [The series identity](lean/A3/Series.lean) also includes the constant term.

The Lean proof verifies the full conjecture by the normal-word argument. The separate PBW derivation has not been formalized lemma by lemma. The [independent calculation](checks/README.md) starts from the original polynomials and gives [3, 11, 40, 146, 538, 2006, 7570](checks/results7.txt) in weights one through seven.

## Reproduce

From this directory, with elan installed, run

~~~sh
(cd lean && lake exe cache get)
bash check.sh
~~~

The [recorded run](lean/verify.txt) uses Lean and Mathlib v4.24.0. It replays all 730 local declarations in 26 modules on top of the imported dependencies. The transitive axioms are propext, Classical.choice and Quot.sound. See the [Lean guide](lean/README.md) for the exact scope. For a separate check, run Python 3.9 or newer with the standard library.

~~~sh
python3 checks/check_symbols.py 7
~~~

To rebuild the paper, run pdfLaTeX three times.

~~~sh
for pass in 1 2 3; do pdflatex -no-shell-escape -halt-on-error a3.tex; done
~~~

The author requested this investigation. OpenAI Codex generated the derivations, manuscript and Lean code and performed the internal checks. This research draft has not undergone independent human peer review. No claim of priority is made.
