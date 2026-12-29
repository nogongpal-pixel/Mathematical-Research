# Quarter-turn symmetric N-queens solutions by central insertion

**Jeongmu Ryu** · Research note · 29 December 2026

[한국어 해설](README.ko.md) · [Paper](proof.pdf) · [LaTeX](proof.tex) · [Source ZIP](queens-universal-source.zip) · [Lean proof](lean/Universal.lean) · [Kernel replay](verification.txt) · [Complete ZIP](n-queens-universal.zip)

## Two consecutive board sizes

**Theorem 1.** For every integer $k\ge4$, some quarter-turn symmetric solution on a $4k\times4k$ board remains a solution when we insert the middle row, the middle column and a queen at their intersection. The enlarged placement still has quarter-turn symmetry.

**Corollary 2.** A quarter-turn symmetric solution exists at every order $n\ge12$ with $n\equiv0$ or $1\pmod4$. This answers [Hexagon 2612.08091v1, Problem 18(1), p. 38](https://hexagonmath.org/pdf/2612.08091v1#page=38). The proof uses separate solutions at orders 12 and 13. The asymptotic question in part 2 is outside its scope.

The [earlier note](https://github.com/nogongpal-pixel/Mathematical-Research/tree/main/problems/n-queens-insertion) tests whether a given placement survives insertion. Here we construct a placement that passes the test at each required order.

## How to read the proof

- [Page 1](proof.pdf#page=1) shows the 16-queen solution and its enlargement to order 17. Download the complete ZIP and open `boards.html` locally to follow one orbit at a time.
- [Pages 2–3](proof.pdf#page=2) reduce both boards to a single pairing of $1,\ldots,2k$. The differences avoid both the pair sums and the sums minus one. A bound on the largest sum makes the induction work.
- [Page 4](proof.pdf#page=4) checks the two small orders and maps the proof to the Lean declarations. [Appendix A](proof.pdf#page=5) prints the 39 starting matchings. The other 117 cases below $k=160$ each use one extension. [Seeds.lean](lean/Seeds.lean) checks the finite certificates.

The even-board matching condition appears in [OEIS A398960](https://oeis.org/A398960). This construction enforces both board conditions simultaneously.

## Reproduce the result

Use Lean 4.19.0, Bash 4 or later, diffutils, awk and Python 3.10 or later. The proof uses the Lean standard library. No Mathlib or third-party Python packages are required. In this directory or the extracted complete ZIP, run

~~~sh
bash lean/check.sh
~~~

From the repository root, run `bash problems/check.sh n-queens-universal`. The script checks that the [seed data](lean/seeds.json) reproduce the generated Lean source, tests sample boards, compiles the modules in a fresh directory and audits [nine declarations](lean/Audit.lean). The [replay](lean/Replay.lean) checks their 2,410 declarations, including all transitive dependencies, in an initially empty kernel at trust level zero. The [record](verification.txt) lists only `propext`, `Classical.choice` and `Quot.sound` as axioms. Lean verifies the witnesses and the induction independently of the Python sample tests.

To see both boards at orders 68 and 69, run `python3 -B lean/construct.py 17`. The [example](example-68.json) lists the pairs and the column occupied in each row before and after insertion. Replace 17 with any integer $k\ge4$ to generate orders $4k$ and $4k+1$.

To typeset the paper, run `pdflatex -no-shell-escape -halt-on-error proof.tex` three times. The single LaTeX file contains the TikZ diagrams, the appendix and the bibliography.

## Authorship and status

Jeongmu Ryu requested this investigation. OpenAI Codex developed the construction, wrote the manuscript and formalized the proof. The earlier project supplies [the board definitions and small examples](lean/QueensInsertion.lean). This research draft makes no claim of priority or independent peer review.
