[All problems](../../README.md) · [한국어 목차](../../README.ko.md)

# Guo–Schlosser · Fourth power

**Fully checked in Lean** · [Proof PDF](proof.pdf) · [LaTeX](proof.tex) · [Download ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/guo-schlosser-fourth-power/guo-schlosser-fourth-power.zip) · [Kernel log](verification.txt)

## Result

Let $d,n$ be positive integers and $r$ an integer. Assume $d,r$ are odd and coprime, $d\ge5$, $r\le d-4$, $2n\ge d-r$ and $d\mid 2n+r$. Negative values of $r$ are allowed. Set $D=(d-r-2)/2$ and $M=n-(2n+r)/d$. For both $B=M$ and $B=n-1$, define

$$
S_B(q)=\sum_{k=0}^{B}\frac{1-q^{2dk+r}}{1-q}\,q^{dDk}
\left(\prod_{j=0}^{k-1}\frac{1-q^{r+dj}}{1-q^{d(j+1)}}\right)^d.
$$

Then $\Phi_n(q)^4$ divides the reduced numerator of $S_B(q)$ in $\mathbb Q[q]$. Two terminating identities eliminate the quadratic correction, and reflection cancels the cubic correction. For $n=p$ prime, specializing at $q=1$ gives

$$
\sum_{k=0}^{B}(2dk+r)
\left(\prod_{j=0}^{k-1}\frac{r+dj}{d(j+1)}\right)^d
\equiv 0\pmod{p^4}.
$$

For prime $n$, $[n]=\Phi_n(q)$, so the fourth power gives the full modulus of Conjecture 3. For composite $n$, the extra factor $[n]/\Phi_n(q)$ can fail. The counterexamples at $n=12,27$ concern this factor.

### Earlier results

[Guo and Schlosser, Theorem 1.1](https://doi.org/10.1017/S0004972721000630) established the third cyclotomic power. At $q=1$ and $B=p-1$, [Guo, Liu and Schlosser, Theorem 1](https://arxiv.org/pdf/2012.13672#page=2) proved the $d=5$ congruence for all admissible $r$. [Wang, Theorem 1.2](https://arxiv.org/pdf/2306.02635#page=3) determined a correction modulo $p^5$ for odd primes. [Jha, Theorem 1.1](https://doi.org/10.5281/zenodo.22761347) treated $d=7,r=1$.

**선행 결과** · $q=1$에서 $d=5$인 경우와 $d=7,r=1$인 경우에는 선행 증명이 있습니다. 이 원고는 허용된 모든 매개변수와 두 상한에서 $\Phi_n(q)^4$ 가분성을 다룹니다.

## Lean verification

The four final statements in `GSMain.lean` use the sums in `GSDefs.lean`. The last argument of `qSum` and `ordinarySum` is the number of terms, $B+1$.

| Theorem in `Four.GS` | Conclusion |
| --- | --- |
| `fourth_power` | Divisibility by $\Phi_n(q)^4$ for both upper bounds |
| `prime_specialization` | Divisibility of the reduced numerator at $q=1$ by $p^4$ |
| `conjecture_one_fourth` | Second case of Conjecture 1, $r=1$, $B=n-1$, $d\mid 2n+1$ |
| `conjecture_two_fourth` | Second case of Conjecture 2, $r=-1$, $B=n-1$, $n>1$, $d\mid 2n-1$ |

Lean constructs the local ring and the logarithmic coordinate modulo $\Phi_n(q)^4$, verifies the interpolation parameters and lifts the summands. It then derives divisibility of the reduced numerator and proves the prime specialization.

**한국어** · 음의 $r$을 포함해 두 상한 모두에서 기약분자가 원분다항식의 네제곱으로 나누어떨어짐을 Lean으로 증명했습니다. 추측 1과 2의 두 번째 경우 및 소수 $p$에서 $q=1$을 대입해 얻는 $p^4$ 합동식도 검증했습니다. 합성수에서 추가 인수를 요구하는 추측 3에는 별도의 반례가 있습니다.

## Sources

- [Original question · Guo and Schlosser, arXiv:2101.09753v1, Conjectures 1–3](https://arxiv.org/abs/2101.09753v1)
- [Manuscript B · Theorem 3.1](../../finite-congruences/paper/main.pdf) · [LaTeX](../../finite-congruences/paper/main.tex#L194-L398)
- [Final theorems](../../finite-congruences/lean/Four/GSMain.lean) · [Definitions](../../finite-congruences/lean/Four/GSDefs.lean) · [Proof map](../../finite-congruences/lean/README.md)
- [Composite counterexamples](../guo-schlosser-3/)
- [Terminating identities](../../finite-congruences/lean/Four/Terminate.lean) · [Expansion](../../finite-congruences/lean/Four/Expansion.lean) · [Reflection](../../finite-congruences/lean/Four/Reflection.lean)

## Reproduce

With Git, Bash and elan installed, run from the repository root. The [audit](Audit.lean) selects the four statements above. The [kernel log](verification.txt) records their types, axioms and replay at trust level zero.

~~~sh
(cd finite-congruences/lean && lake exe cache get)
bash problems/check.sh guo-schlosser-fourth-power
~~~

If you downloaded the [standalone package](guo-schlosser-fourth-power.zip), extract it and run `(cd lean && lake exe cache get)` and `bash check.sh` there. The package includes this reading edition, its Lean imports and the replay record. [Verification guide](../README.md)
