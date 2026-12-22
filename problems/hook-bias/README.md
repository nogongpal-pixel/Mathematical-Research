# Fixed-length hook biases

Manuscript F · Research draft

[Paper (PDF)](paper/HookBias.pdf) · [LaTeX](paper/main.tex) · [Complete ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/hook-bias/hook-bias.zip) · [arXiv source ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/hook-bias/hook-bias-arxiv.zip) · [Lean ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/hook-bias/hook-bias-lean.zip) · [한국어 감수 기록](audit/review-ko.md)

Dhar, Kim, Kim and Yee asked two questions in the last paragraph of [Section 7, page 26](https://arxiv.org/pdf/2603.01112v1#page=26). Both concern the total number of cells of hook length $t$ across partitions of $n$. For each fixed integer $t\ge3$, the paper proves the following inequalities for all sufficiently large $n$. The threshold may depend on $t$.

**Prior work.** For both pairs, [Dhar, Kim, Kim and Yee, Theorems 1.2 and 1.5](https://arxiv.org/pdf/2603.01112v1#page=2) show that the gap class has more one-hooks and fewer two-hooks for sufficiently large $n$. The inequalities below extend the two-hook direction. [Craig, Dawsey and Han, Theorem 1.2](https://arxiv.org/pdf/2311.15013v2#page=3) treat all fixed lengths $t\ge2$ for a different pair, partitions into odd parts and partitions into distinct parts.

**한국어** · 원논문 정리 1.2와 1.5에 따르면 두 경우 모두 충분히 큰 $n$에서 간격 조건을 둔 분할 쪽에 길이 1인 갈고리가 더 많고 길이 2인 갈고리는 더 적습니다. 이 원고는 길이 2에서의 부등호 방향이 고정된 모든 $t\ge3$에서도 유지됨을 보입니다.

## Rogers-Ramanujan

The first class requires gaps of at least two. The second permits parts congruent to $1,4$ modulo $5$. Writing $\varphi=(1+\sqrt5)/2$, we obtain

$$
r_{1,t}(n)<r_{2,t}(n),\qquad
\limsup_{n\to\infty}\frac{r_{1,t}(n)}{r_{2,t}(n)}\le 2\log\varphi<1.
$$

The Lean theorems `Hook.rogers_ramanujan` and `Hook.rr_limsup` take `Hook.RR_one` as input. This is the one-hook ratio limit $(5/2)\log\varphi$ from Theorems 1.3 and 1.4 of the source paper.

## Little Göllnitz

The first class again requires gaps of at least two and forbids odd parts differing by two. The second permits parts congruent to $1,5,6$ modulo $8$. We obtain

$$
g_{1,t}(n)<g_{2,t}(n),\qquad
\limsup_{n\to\infty}\frac{g_{1,t}(n)}{g_{2,t}(n)}\le \frac{19}{18}\log(1+\sqrt2)<1.
$$

The Lean theorems `Hook.little_gollnitz` and `Hook.lg_limsup` take `Hook.LG_one` as input. This is the one-hook ratio limit $(4/3)\log(1+\sqrt2)$ from Theorems 1.6 and 1.7 of the source paper.

## Proof and verification

Each row in either gap class ends in a one-hook and contains at most one cell of any fixed hook length. On the congruence side the proof deletes one shorter part at a time, groups the resulting counts into arithmetic progressions and controls the error by a counting argument. This gives Theorem 2.1 for any periodic set of allowed parts containing one.

The general counting theorem and its limiting ratios are proved in Lean without external asymptotic estimates. For Theorem 1.1 the two one-hook limits above are **explicit hypotheses**. The analytic proofs of those cited limits are outside this formalization.

[Final statements](lean/MainResult.lean) · [Quantitative bounds](lean/Quantitative.lean) · [Types and axioms](lean/Audit.lean) · [Kernel replay](lean/replay.txt) · [Repeat run](lean/replay-repeat.txt)

The eight targets and their dependencies comprise 17,371 declarations. Both runs started with an empty kernel environment at trust level zero and allowed only `propext`, `Classical.choice` and `Quot.sound`. See the [Lean guide](lean/README.md) for the proof structure.

## Reproduce

From the extracted complete ZIP or this directory in a clone, run

~~~sh
sha256sum -c SHA256SUMS
(cd lean && lake exe cache get && lake env bash check.sh)
python3 audit/recurrence_check.py
python3 audit/generating_check.py
~~~

To compile the manuscript, run pdfLaTeX on `paper/main.tex` from the `paper` directory at least twice. The submission ZIP contains only `main.tex` with an inline bibliography.

The author selected the questions. OpenAI Codex developed the arguments, wrote the manuscript and Lean code, and performed the checks. The [literature search](audit/report.md) and [query log](audit/search.tsv) document the coverage and limitations. Neither priority nor independent peer review is claimed.
