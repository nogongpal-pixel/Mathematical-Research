# Central insertion for quarter-turn symmetric N-queens solutions

**Jeongmu Ryu** · Research note · 29 December 2026

[한국어 해설](README.ko.md) · [Paper](proof.pdf) · [LaTeX](proof.tex) · [Source ZIP](queens-source.zip) · [Lean proof](lean/QueensInsertion.lean) · [Kernel replay](verification.txt) · [Complete ZIP](n-queens-insertion.zip)

## What changes when we insert a middle row and column?

Start with a quarter-turn symmetric solution on a board of order $2m$. Insert a row and a column after index $m$ and place a queen at their intersection. The new queen is always safe. Two old queens can start attacking each other.

**Criterion.** For every pair of old queens, compare their absolute row and column differences. The enlargement succeeds if and only if no pair satisfies both of the following conditions.

1. The two differences differ by exactly one.
2. Only the smaller difference increases when the middle row and column are inserted.

A difference increases by one precisely when its two coordinates lie on opposite sides of the insertion point. These are the only changes to the differences, so the two new differences are equal exactly in the forbidden case. This is [Theorem 1](proof.pdf#page=1), formalized as `Queens.insertion_iff`.

## A counterexample to universal success

The input in [Hexagon 2612.08091v1, Problem 18, p. 37](https://hexagonmath.org/pdf/2612.08091v1#page=37) has a pair at $(1,5)$ and $(6,9)$. Their gaps are $(5,4)$. Insertion after index 6 sends the second queen to $(6,10)$ and leaves the first in place. The new gaps are $(5,5)$, giving a diagonal attack. [Figure 1](proof.pdf#page=3) shows the two boards.

A separate symmetric solution of order 13 is checked in `Queens.valid13`. The note answers a question about this particular extension rule. Ahrens's general existence question and the asymptotic counting question on [p. 38](https://hexagonmath.org/pdf/2612.08091v1#page=38) are outside its scope.

## Reproduce

From this directory or the extracted complete ZIP, run the following with Bash, diffutils and Lean 4.19.0 (or elan). The project uses the standard library only.

~~~sh
bash lean/check.sh
~~~

From the repository root the equivalent command is `bash problems/check.sh n-queens-insertion`. For a direct check of the proof file, run `cd lean && lean -DwarningAsError=true QueensInsertion.lean`.

The [audit](lean/Audit.lean) prints the types and axioms of all 17 theorems. The [replay program](lean/Replay.lean), copied from the repository's [shared checker](../../verification/TrustZero.lean), rechecks their transitive dependencies in an initially empty Lean kernel at trust level zero. The [record](verification.txt) covers 1,569 declarations and the standard axioms `propext`, `Classical.choice` and `Quot.sound`. This is a separate audit from the combined report on manuscripts A–K.

To rebuild the paper, run `pdflatex -no-shell-escape -halt-on-error proof.tex` three times in this directory. The board diagrams are drawn in TikZ from the column lists. No external artwork is needed.

## Authorship and status

Jeongmu Ryu requested this investigation. OpenAI Codex developed the argument and prepared the manuscript and Lean formalization. The order-twelve placement is credited to its source in the paper. This research note makes no claim of priority or independent peer review.

**Model ID:** GPT-6 (exact ID unavailable)
