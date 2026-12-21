[All problems](../../README.md) · [한국어 목차](../../README.ko.md)

# Guo–Schlosser · Fourth power

**Partially checked in Lean** · [Proof PDF](proof.pdf) · [LaTeX](proof.tex) · [Download ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/guo-schlosser-fourth-power/guo-schlosser-fourth-power.zip) · [Kernel log](verification.txt)

## Result

Let $d,r$ be coprime odd integers with $d\ge5$ and $r\le d-4$. Assume $n\ge(d-r)/2$ and $d\mid 2n+r$. For the sum in the paper, both truncations satisfy

$$
S_B(q)\equiv0\pmod{\Phi_n(q)^4},\qquad
B=n-(2n+r)/d\ \text{or}\ n-1.
$$

At a primitive root two terminating specializations cancel the quadratic correction. Reflection cancels the cubic correction. If $n$ is prime, $[n]=\Phi_n(q)$, so this gives the full proposed modulus in that case.

**Lean scope.** The abstract local argument includes interpolation, expansions and reflection. The written argument supplies the concrete local ring and field, parameter conditions and lifts of the summands. It also derives polynomial divisibility and the prime specialization at $q=1$.

**한국어** · 두 종료 항등식, 3차 전개와 반사에 의한 소거를 검증했습니다. 구체적인 국소환과 사상, 매개변수 조건, 다항식의 가분성 및 소수에서의 $q=1$ 특수화는 원고에서 증명했습니다.

## Sources

- [Original question · Guo and Schlosser, arXiv:2101.09753v1, Conjectures 1–3](https://arxiv.org/abs/2101.09753v1)
- [Manuscript B · Theorem 3.1, pp. 3–6](../../finite-congruences/paper/main.pdf) · [Relevant LaTeX](../../finite-congruences/paper/main.tex#L190-L382)
- [`Four.Expansion.both_of_field`](../../finite-congruences/lean/Four/Expansion.lean#L307)

[Terminating sums](../../finite-congruences/lean/Four/Terminate.lean) · [Reflection](../../finite-congruences/lean/Four/Reflection.lean) · [Composite counterexamples](../guo-schlosser-3/)

## Reproduce

With Git, Bash and elan installed, run from the repository root. The [audit](Audit.lean) selects this problem’s statements.

~~~sh
(cd finite-congruences/lean && lake exe cache get)
bash problems/check.sh guo-schlosser-fourth-power
~~~

If you downloaded the [standalone package](guo-schlosser-fourth-power.zip), extract it and run `(cd lean && lake exe cache get)` and `bash check.sh` there. The package includes this reading edition, its Lean imports and the replay record. [Verification guide](../README.md)
