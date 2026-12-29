# arXiv submission metadata

## Title

Four leading Laurent coefficients of the massless on-shell ladder box at arbitrary loop order

## Author

Jeongmu RYU

## Abstract

For a planar ladder with four massless external legs and unit propagator powers in $4-2\varepsilon$ dimensions, we derive the first four Laurent coefficients for each fixed positive loop order and real $x=t/s>0$. The leading coefficient agrees with the one-row case of the rectangular fishnet formula of Arkani-Hamed, Hillman and Mizera. The next three coefficients give the all-loop formulas conjectured by Cesinger, Kardos, Klann, Moch and Schnetz in arXiv:2611.39615. A change of Schwinger parameters produces two ordered samples with independent exponential spacings on each half-axis. We show that only one- and two-spacing corrections enter through relative order three. We also obtain the corresponding formal Bessel generating function. We formalize both results in Lean 4 starting from the positive Schwinger integral.

## Comments

11 pages, 2 tables. Lean 4 proofs of the four coefficients and the coefficientwise generating function start from the positive Schwinger integral. The final section describes the verification and use of AI.

## Suggested primary category

hep-th (High Energy Physics – Theory), following [the source preprint](https://arxiv.org/abs/2611.39615v1).

## Formal proof

[Lean sources and verification instructions](lean/README.md) · [Theorem statements](lean/statements.txt) · [Kernel replay](lean/replay.txt)

## Source files

The [source archive](ladder-arxiv.zip) contains only [ladder.tex](ladder.tex), at the root. The main file uses the standard article class with pdfLaTeX. All references are inline. No bibliography processor, figures, shell escape, Lean installation or Python installation is needed for compilation. The [reference PDF](ladder.pdf) and this metadata sheet are separate from the source archive.

The archive was compiled locally after extraction. It has not been submitted to arXiv or tested by its submission system. Authorship, responsibility for the AI-generated derivation and the choice of license require the author's own review before any public submission.
