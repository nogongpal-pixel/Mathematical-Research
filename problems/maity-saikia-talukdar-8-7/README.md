# Maity–Saikia–Talukdar Conjecture 8.7

[Paper](proof.pdf) · [LaTeX](proof.tex) · [arXiv source](mst87-arxiv.zip) · [Complete ZIP](maity-saikia-talukdar-8-7.zip) · [Lean ZIP](MST87-Conjecture-8.7-Lean.zip) · [Kernel record](verification.txt) · [한국어 해설](README.ko.md)

**Research draft · 23 December 2026**

For every integer $n\ge 0$ and every $B\in\{1365,2373,2877\}$,

$$
t(3528n+B)\equiv 0 \pmod{512}.
$$

Here $t(m)$ counts overpartitions of $m$ with restricted odd differences. Only the last occurrence of each part may be overlined. When consecutive parts differ by an odd number, the larger one must be overlined. The same rule compares the smallest part with zero. See [the original definition on p. 2](https://arxiv.org/pdf/2612.30124v1#page=2) and [Conjecture 8.7 on p. 22](https://arxiv.org/pdf/2612.30124v1#page=22).

## Two proofs

Sections 1–3 of the [paper](proof.pdf) use Radu's criterion and an exact check of 4,080 terms per progression. [Two implementations](check/) agree on all 14,450,689 residues through degree 14,450,688, including 4,096 terms in each progression. The extra terms are a consistency check. See the [calculation log](computation.txt).

Sections 4–5 describe a separate **unconditional Lean proof**. Write $f_d=\prod_{j\ge1}(1-q^{dj})$. For every $n\ge0$ the proof gives

$$
t(72n+69)\equiv 128[q^n]f_1^{14}f_3^3\pmod{512}.
$$

Writing $B=72i+69$ reduces the problem to vanishing modulo 4 at indices $49n+i$ for $i=18,32,39$. A 7-dissection proves all three cases. The kernel checks the finite polynomial identities used in the dissection. The proof does not depend on Radu's criterion or a numerical test of initial coefficients.

| Step | Lean source and declaration in `MST87` |
| --- | --- |
| Counting admissible lists of positive parts | [Gaps.original_count](lean/MST87/Original.lean) |
| Generating function | [TT_clear](lean/MST87/Whole.lean) |
| Reduction to the three coefficient classes | [seventy_two and equiv_seven](lean/MST87/ShortFinal.lean) |
| Polynomial certificates and series | [TableSound](lean/MST87/TableSound.lean) · [Projected](lean/MST87/Projected.lean) |
| All three progressions | [conjecture_8_7 and all_three](lean/MST87/Theorem.lean) |
| Divisibility of the cardinality in the original definition | [conjecture_8_7_dvd](lean/MST87/Count.lean) |

Detailed notes cover [the bijection](notes/gaps.md), [the reduction to modulus four](notes/reduction.md) and [the 7-dissection](notes/seven.md). The [initial reduction](lean/MST87/Main.lean) contains a conditional theorem from the first approach. The final unconditional entry points are **Theorem.lean** and **Count.lean**.

## Reproduce

Use Git, Bash and [elan](https://github.com/leanprover/elan). Run these commands here or in the extracted Lean or complete ZIP. The initial Mathlib download needs a network connection.

```bash
sha256sum -c --quiet lean-sha256.txt
(cd lean && lake exe cache get)
bash lean/check.sh
```

The project pins Lean and Mathlib 4.24.0. The [first replay](theorem-only.txt) checked three targets with 18,167 declarations in their dependency closure. The [combined replay](kernel-raw.txt) checked [57 targets](lean/targets.txt), including the counting formulation, with a shared closure of 18,711 declarations across 778 modules. The counts overlap. [Replay.lean](lean/Replay.lean) starts from an empty kernel at trust level zero, checks dependencies and compares each target's type and proof term. Only `propext`, `Classical.choice` and `Quot.sound` were used. The line listing excluded constants names dependencies that the checker rejects.

To typeset the paper run `pdflatex proof.tex` twice. To reproduce the separate finite check, install a C++17 compiler and the Python dependency in [requirements.txt](check/requirements.txt), then run `bash check/run.sh` on a little-endian Linux machine. The Lean proof requires neither Python nor C++.

## Authorship and review

The author requested the investigation. OpenAI Codex developed the proofs, wrote the manuscript and produced the Lean sources and verification scripts. This is a research draft. Priority and independent peer review are unconfirmed.
