# Jha’s series for π⁴ and its companion congruence

[Paper (PDF)](paper/jha-equation-9.pdf) · [LaTeX](paper/main.tex) · [Lean proofs](lean/README.md) · [Kernel log](lean/verification.txt) · [Complete package](downloads/v1.1.0/jha-complete.zip)

The manuscript addresses questions (1) and (2) in §10 of
[Sumit Kumar Jha’s preprint](https://doi.org/10.5281/zenodo.24769400).
The two problems involve the same rational numbers

$$
T_t = \frac{(-1)^t (566t^2-445t+89)\binom{3t}{t}}
     {t^4(2t-1)(3t-1)\binom{2t}{t}^3}, \qquad t\ge 1.
$$

**Conjecture 9.5 (C).** For every prime $p>5$, each term in the following sum
is $p$-integral and

$$
\sum_{t=1}^{(p-1)/2} T_t \equiv 0 \pmod p.
$$

The proof cancels the factor $3t-1$ in the rationals before reducing modulo $p$.
This handles the possible term with $3t-1=p$. Section 4 sums a finite
Wilf–Zeilberger relation over a rectangle and a triangle. A reflection identity
cancels the contributions from two edges.

**Equation (9).** The infinite series converges absolutely and satisfies

$$
\sum_{t=1}^\infty T_t=-\frac{2\pi^4}{5}.
$$

Section 2 differentiates the same rational Wilf–Zeilberger pair and sums it
over an infinite grid. Section 3 gives a second proof using
[Shalev’s Theorem 3.1(ii)](https://arxiv.org/abs/2610.04770v1).

## What Lean checked

| Result | Lean statement | Declarations replayed |
| --- | --- | ---: |
| Conjecture 9.5 | [`Jha.conjecture_9_5`](lean/Jha/Congruence.lean) | 14,662 |
| Equation (9) | [`Jha.equation_nine`](lean/Jha.lean) | 47,435 |

For (C), Lean proves that $p$ divides the numerator of the reduced rational
sum and does not divide its denominator. For the infinite series, the
`HasSum` statement includes both convergence and the value. Each
[kernel replay](lean/Replay.lean) starts from an empty environment at trust
level zero and includes the theorem and its dependencies. The two sets overlap.
Both checks used only `propext`, `Classical.choice` and `Quot.sound`.

Corollary 4.3 on Zhao’s truncation modulo $p^9$ invokes Jha’s Theorem 9.1(3).
That reduction and the second proof in Section 3 are outside the Lean
formalization. The [supplementary SymPy check](secondary/README.md)
verifies the algebra of the second proof.

## Reproduce the verification

With [elan](https://github.com/leanprover/elan) installed, run these commands
from the repository root. The project pins Lean and Mathlib to version 4.24.0.

```sh
cd lean
lake exe cache get
bash check.sh
```

See the [Lean guide](lean/README.md) for the module map and replay procedure.
To check the files in the complete package or the repository on Linux,
run `sha256sum -c SHA256SUMS.txt` from its root.

## Build the paper

The bibliography is included in the LaTeX source. From the repository root, run

```sh
cd paper
export SOURCE_DATE_EPOCH=1797782400 FORCE_SOURCE_DATE=1
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

The local build writes `paper/main.pdf`. The archived manuscript is
[`paper/jha-equation-9.pdf`](paper/jha-equation-9.pdf).

## Versions

* [v1.1.0](https://github.com/nogongpal-pixel/Jha-Equation-9/releases/tag/v1.1.0) adds the proof of Conjecture 9.5, the corollary and both verification records.
* [v1.0.0](https://github.com/nogongpal-pixel/Jha-Equation-9/releases/tag/v1.0.0) contains the original manuscript on the infinite series.

## AI disclosure

The author requested the investigation and its formal verification.
OpenAI’s Codex developed the mathematical arguments, wrote the Lean
formalization and verification scripts, and drafted the manuscript.
