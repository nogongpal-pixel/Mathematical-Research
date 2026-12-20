[All problems](../../README.md) · [한국어 목차](../../README.ko.md)

# Jha §10 (3) · Weight four

**Partially checked in Lean** · [Proof PDF](proof.pdf) · [LaTeX](proof.tex) · [Download ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/jha-weight-four/jha-weight-four.zip) · [Kernel log](verification.txt)

## Result

For primes $p>5$, label each index $j$ by $-pj\bmod4$. The three relations use increasing multiple harmonic sums $H$ with these labels. For example,

$$
4H_{13}(2,0)=2H_{13}(0,0)-H_4(1).
$$

The exact calculation increases the double and triple ranks from 46 and 189 to 47 and 191. These numbers agree with Jha’s report. The missing rows were not printed, so the rank comparison cannot identify them individually.

**Lean scope.** Three integer certificates yield the stated identities from selected input rows. The proof of the rows and the rank calculation remain outside Lean. The ZIP includes the matrix generator, rational elimination, integer certificates and checks for all 373 columns.

**한국어** · 주어진 출발식에서 세 결론이 따라오는 과정을 검증했습니다. 출발식의 일반 증명과 행렬의 랭크 계산은 Lean 검증 범위 밖입니다. 원문에 실리지 않은 식과 개별적으로 같은지는 알 수 없습니다.

## Sources

- [Original question · Jha §8.3 and §10 (3)](https://doi.org/10.5281/zenodo.24769400)
- [Manuscript B · Theorem 6.1, pp. 14–17](../../finite-congruences/paper/main.pdf) · [Relevant LaTeX](../../finite-congruences/paper/main.tex#L957-L1235)
- [`Four.WeightFour.double_sum`](../../finite-congruences/lean/Four/WeightFour.lean#L80)
- [`Four.WeightFour.triple_first`](../../finite-congruences/lean/Four/WeightFour.lean#L90)
- [`Four.WeightFour.triple_second`](../../finite-congruences/lean/Four/WeightFour.lean#L103)

[Exact calculation](../../finite-congruences/check/weight4/) · [Input certificates](../../finite-congruences/check/weight4/w4cert.json) · [Weight three](../jha-weight-three/)

## Reproduce

With Git, Bash and elan installed, run from the repository root. The [audit](Audit.lean) selects this problem’s statements.

~~~sh
(cd finite-congruences/lean && lake exe cache get)
bash problems/check.sh jha-weight-four
~~~

If you downloaded the [standalone package](jha-weight-four.zip), extract it and run `(cd lean && lake exe cache get)` and `bash check.sh` there. The package includes this reading edition, its Lean imports and the replay record. [Verification guide](../README.md)
