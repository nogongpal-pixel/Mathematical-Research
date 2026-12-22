[All problems](../../README.md) · [한국어 목차](../../README.ko.md)

# Jha §10 (3) · Weight four

**Three identities and projected ranks verified in Lean** · [Proof PDF](proof.pdf) · [LaTeX](proof.tex) · [Download ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/jha-weight-four/jha-weight-four.zip) · [Kernel log](verification.txt)

## Result

For **every prime $p>5$**, including $7$, the following three identities hold in $\mathbb F_p$. Label an index by $\rho(j)=-pj\bmod 4$ and write

$$
H_{s_1\ldots s_d}(a_1,\ldots,a_d)=
\sum_{\substack{0 < j_1 < \cdots < j_d < p\\ \rho(j_i)=a_i\ (1\le i\le d)}}
\frac{1}{j_1^{s_1}\cdots j_d^{s_d}}.
$$

Put $B=H_2(1)$, $D=H_4(1)$, $\Omega=H_{13}(0,0)$ and $\Psi=H_{112}(0,0,0)$. Then

$$
\begin{aligned}
4H_{13}(2,0)&=2\Omega-D,\\
36H_{112}(1,2,1)&=-4\Psi-2\Omega+2D-B^2,\\
72H_{112}(1,2,3)&=40\Psi+32\Omega+D+10B^2.
\end{aligned}
$$

For Jha’s original residues, replace each label $a$ by $-pa\bmod 4$. Both conventions are formalized.

### Scope of the rank comparison

[Jha, §§8.3 and 10(3)](https://doi.org/10.5281/zenodo.24769400) reports the rank gaps without printing three specific missing equations. The comparison below concerns the projected matrices defined in this paper. It establishes the same rank gains without identifying any unpublished rows.

### Why these three equations suffice

The substitution $x\mapsto(1-x)/(1+x)$ produces a polynomial identity. Evaluating it at fourth roots of unity and separating the components gives six equations. Lean proves these equations and the 254 distinct elementary rows used in the integer certificates. The three combinations give the displayed equations multiplied by $64$, $3456$ and $432$. Each multiplier is invertible for $p>5$.

To test independence, keep the 192 triple and 48 double columns. On the kernel of the 1,132 projected elementary rows, imposing the three equations is equivalent to imposing all six components. Lean proves the following ranks over $\mathbb Q$ and every $\mathbb F_p$ with $p>5$.

| Projected system | Elementary rows | With the three identities | Gain |
| --- | ---: | ---: | ---: |
| Triples | 189 | 191 | 2 |
| Doubles after eliminating triples | 46 | 47 | 1 |
| All 240 columns | 235 | 238 | 3 |

This fills the rank gaps reported in Jha §8.3 for the explicit system above. Jha did not print the individual weight-four equations or a full matrix, so an equation-by-equation identification is unavailable. No claim is made that the remaining sums are independent as functions of $p$. The separate 373-column ranks and specific minor determinants are checked with exact Python arithmetic.

**한국어** · 모든 소수 $p>5$에서 이중합 한 식과 삼중합 두 식을 증명했습니다. 증명에 쓰인 출발식도 Lean으로 유도했습니다. 원고에 명시한 행렬에서 세 식이 독립적으로 랭크를 올리며, 증가량은 Jha가 보고한 차이와 일치합니다. 원문에는 가중치 4의 개별 식이 실려 있지 않아 각 식의 동일성은 확인할 수 없습니다.

## Sources

- [Original question · Jha §8.3 and §10 (3)](https://doi.org/10.5281/zenodo.24769400)
- [Manuscript B · Theorem 6.1 and §7](../../finite-congruences/paper/main.pdf) · [LaTeX](../../finite-congruences/paper/main.tex#L1114-L1392)
- [Main theorem in Jha’s notation and the six rank equalities](../../finite-congruences/lean/Four/W4Complete.lean) · [Residue conversion](../../finite-congruences/lean/Four/W4Original.lean)
- [Polynomial identity](../../finite-congruences/lean/Four/W4Mobius.lean) · [Components](../../finite-congruences/lean/Four/W4Color.lean) · [Input proofs and all three conclusions](../../finite-congruences/lean/Four/W4Final.lean)
- [Rank proof](../../finite-congruences/lean/Four/W4IndependentRank.lean) · [Equivalence with the six components](../../finite-congruences/lean/Four/W4IndependentSix.lean) · [Exact calculation](../../finite-congruences/check/weight4/)

## Reproduce

With Git, Bash and elan installed, run from the repository root. The [audit](Audit.lean) lists the 14 statements replayed with their dependencies from an empty Lean kernel.

~~~sh
(cd finite-congruences/lean && lake exe cache get)
bash problems/check.sh jha-weight-four
python3 -B finite-congruences/check/weight4/check_generated.py
python3 -B finite-congruences/check/weight4/export_semantic.py --check
~~~

In the [standalone ZIP](jha-weight-four.zip) run `(cd lean && lake exe cache get)` and `bash check.sh`. The Python checks use the same paths without the `finite-congruences/` prefix. See the [verification guide](../README.md).

The author requested the investigation. OpenAI Codex generated the mathematical arguments, manuscript, code and checks. No independent peer review or priority claim is implied.
