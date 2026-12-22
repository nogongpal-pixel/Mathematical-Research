[All problems](https://github.com/nogongpal-pixel/Mathematical-Research#problems) · [한국어 안내](README-ko.md) · [한국어 해설 PDF](paper/DK72-ko.pdf)

# Dousse–Kim · Conjecture 7.2

**Unimodality of the overpartition Gaussian polynomial**

[Paper](paper/DK72.pdf) · [LaTeX](paper/DK72.tex) · [Lean proof](Lean/Main.lean) · [Kernel log](Lean/logs/replay.txt) · [Complete ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/dousse-kim-7-2/dousse-kim-7-2.zip) · [Lean ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/dousse-kim-7-2/DK72-Lean.zip)

## Result

For any two nonnegative integers $m,n$, let $a_j$ count overpartitions of $j$ into at most $m$ parts, each at most $n$. The last occurrence of each distinct part may be overlined. There is an index $p$ such that

$$
a_0 \le \cdots \le a_p \ge \cdots \ge a_{mn}.
$$

A plateau is allowed. This is [Conjecture 7.2 of Dousse and Kim, p. 18](https://arxiv.org/pdf/1701.07915v2#page=18) at $t=1$.

**Related conjectures.** As Dousse and Kim explain in Remark 2, the separate unimodality conditions in Conjecture 7.1 do not immediately give unimodality of the sum. [Keith's Conjecture 1](https://arxiv.org/pdf/2001.08351v1#page=2) fixes the size and varies the color counts. [Kang's counterexample](https://doi.org/10.5281/zenodo.23718211) uses three colors at size 325. Here the size $j$ varies and each $a_j$ sums over all choices of overlines.

The contribution with $k$ overlined parts is symmetric and unimodal around $(mn+k)/2$. The centers vary with $k$. The proof controls the sum between the extreme centers by studying second differences. After exchanging the two sides if necessary, it treats three ranges.

| Range with $m\le n$ | Argument | Lean |
| --- | --- | --- |
| $m\le 6$ | The paper uses quasipolynomials. Lean proves the first-difference inequalities directly. | [Small widths](Lean/SmallSix.lean) · [Details](Widths.md) |
| $7\le m\le n\le 99$ | Exact integer calculations encode the coefficient recurrence with a proved bound against carries. | [Packed coefficients](Lean/Packed.lean) |
| $7\le m\le n$, $n\ge 100$ | A positive contribution near the origin exceeds the absolute bound on the rest of the Fourier integral. | [Integral estimates](Lean/Large.lean) |

## Formal statement and evidence

[Main.lean](Lean/Main.lean) proves the recurrence version `DK72.conjecture_7_2` and the Gaussian polynomial version `DK72.conjecture_7_2_polynomial`. Both quantify over all natural dimensions without further hypotheses. [Origin.lean](Lean/Origin.lean) identifies the coefficients in equations (2.2) and (2.3) of the source article. [Types and axioms](Lean/logs/types.txt) records the exact Lean definitions.

The [replay](Lean/Replay.lean) starts with an empty environment at trust level zero in Lean's own kernel. It rechecked 41,260 declarations for the [two final theorems and fourteen supporting results](Lean/targets.txt). The only axioms were `propext`, `Classical.choice` and `Quot.sound`. The [arithmetic checks for the paper](checks/CROSSCHECK.md) run separately. The Lean proof uses no results imported from those scripts.

## Reproduce

From this folder or the extracted complete ZIP, install Git, Bash and [elan](https://github.com/leanprover/elan), then run

```sh
sha256sum -c SHA256SUMS
cd Lean
lake exe cache get
bash check.sh
```

The Lean-only ZIP opens directly in the project folder. Omit `cd Lean` there. The script rebuilds the modules and replaces the local logs. See the [project guide](Lean/README.md) for the pinned versions, memory requirements and proof map. To typeset the [paper](paper/DK72.tex), use pdfLaTeX twice. The [Korean guide](paper/DK72-ko.tex) uses XeLaTeX with Noto Serif CJK KR and Noto Sans CJK KR.

The author requested the investigation. OpenAI Codex developed the arguments, wrote the manuscripts and Lean code, and ran the checks. This research draft makes no claim of priority, independent human peer review or verification by a second kernel implementation.
