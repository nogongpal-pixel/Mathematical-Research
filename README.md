# Two proofs of Jha’s series for π⁴

[Read the paper (PDF)](paper/jha-equation-9.pdf) · [LaTeX source](paper/main.tex) · [Lean theorem](lean/Jha.lean) · [Verification log](lean/verification.txt)

This repository contains the manuscript and its supporting code for
[equation (9) of Sumit Kumar Jha’s preprint](https://doi.org/10.5281/zenodo.24769400)
(§9.5, p. 28, and §10, problem 2). The real series converges absolutely and satisfies

$$
\sum_{t=1}^{\infty}
\frac{(-1)^t (566t^2-445t+89)\binom{3t}{t}}
     {t^4(2t-1)(3t-1)\binom{2t}{t}^3}
= -\frac{2\pi^4}{5}.
$$

The separate congruence (C) in Jha’s Conjecture 9.5 is outside the scope of this work.

## What was checked

* **Section 2.** The direct proof differentiates a rational Wilf–Zeilberger pair.
  [`Jha.equation_nine`](lean/Jha.lean) states the convergence and value together
  using `HasSum` with the index shift $t=n+1$. The [kernel replay](lean/Replay.lean)
  starts from an empty Lean environment at trust level zero. The recorded run
  checked 47,435 declarations including the theorem and its dependencies.
  Lean reported only `propext`, `Classical.choice` and `Quot.sound`.
* **Section 3.** The second proof extracts a coefficient from
  [Shalev’s Theorem 3.1(ii)](https://arxiv.org/abs/2610.04770v1).
  The [supplementary SymPy check](secondary/README.md) verifies the algebra
  using Shalev’s source. This second proof has not been formalized in Lean.

## Reproduce the verification

With [elan](https://github.com/leanprover/elan) installed, run these commands
from the repository root. The project pins Lean and Mathlib to version 4.24.0.

```sh
cd lean
lake exe cache get
bash check.sh
```

See the [Lean guide](lean/README.md) for the module map, assumptions and replay procedure.
To verify the archived inputs and outputs from the repository root on Linux, run
`sha256sum -c SHA256SUMS.txt`.

## Build the paper

The bibliography is included in the LaTeX source. From the repository root,
run pdfLaTeX until the references have settled.

```sh
cd paper
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

The local build writes `paper/main.pdf`. The archived manuscript is
[`paper/jha-equation-9.pdf`](paper/jha-equation-9.pdf).

## AI disclosure

The author requested the investigation and its formal verification.
OpenAI’s Codex developed both arguments, wrote the Lean formalization and
verification scripts, and drafted the manuscript.
