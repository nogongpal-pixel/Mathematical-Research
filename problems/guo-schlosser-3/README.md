[All problems](../../README.md) · [한국어 목차](../../README.ko.md)

# Guo–Schlosser · Conjecture 3

**Counterexamples checked in Lean** · [Proof PDF](proof.pdf) · [LaTeX](proof.tex) · [Download ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/guo-schlosser-3/guo-schlosser-3.zip) · [Kernel log](verification.txt)

## Result

For $d=5$ and $r=1$, the reduced numerator of the proposed sum fails divisibility by $[n]=(1-q^n)/(1-q)$ for each of these choices.

| $n$ | Upper bounds | Obstruction |
| ---: | --- | --- |
| 12 | 7 and 11 | A primitive cube root |
| 27 | 16 and 26 | A primitive cube root |

This disproves the proposed modulus $[n]\Phi_n(q)^3$ under the reduced-numerator convention. The failure at a proper divisor of $n$ is consistent with fourth-order vanishing at primitive $n$th roots.

**Lean scope.** The four counterexamples concern the original rational functions after cancellation. The proof evaluates the common-denominator numerator at $q=3$. For bounds $7,11,16,26$, the resulting residues modulo $13^{5\lfloor B/3\rfloor+1}$ are respectively $6,4,3,3$ times $13^{5\lfloor B/3\rfloor}$.

**한국어** · 약분한 분자를 기준으로 $n=12,27$에서 원문이 제시한 두 상한 모두 반례임을 검증했습니다. 원시근에서의 네제곱 결과와는 구분해야 합니다.

### Which factor fails?

Under the same reduced-numerator convention, the $n=12$ example also conflicts with the $[n]$ factor in [Guo and Schlosser, Lemma 3 and Theorem 2, (1.6)](https://doi.org/10.1007/s13398-021-01070-y). The [later third-power result](https://doi.org/10.1017/S0004972721000630) only concerns primitive $n$th roots. Here a primitive cube root detects the obstruction at a proper divisor of $n$.

## Sources

- [Original question · Guo and Schlosser, arXiv:2101.09753v1, Conjecture 3](https://arxiv.org/abs/2101.09753v1)
- [Manuscript B · Proposition 3.3 and odd example, p. 6](../../finite-congruences/paper/main.pdf) · [Relevant LaTeX](../../finite-congruences/paper/main.tex#L400-L453)
- [`Four.Counter.counterexample12`](../../finite-congruences/lean/Four/CounterBoth.lean#L135)
- [`Four.Counter.counterexample27`](../../finite-congruences/lean/Four/CounterBoth.lean#L142)

[Original definitions](../../finite-congruences/paper/main.tex#L194-L220) · [Fourth-power theorem](../guo-schlosser-fourth-power/)

## Reproduce

With Git, Bash and elan installed, run from the repository root. The [audit](Audit.lean) selects this problem’s statements.

~~~sh
(cd finite-congruences/lean && lake exe cache get)
bash problems/check.sh guo-schlosser-3
~~~

If you downloaded the [standalone package](guo-schlosser-3.zip), extract it and run `(cd lean && lake exe cache get)` and `bash check.sh` there. The package includes this reading edition, its Lean imports and the replay record. [Verification guide](../README.md)
