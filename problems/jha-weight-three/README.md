[All problems](../../README.md) · [한국어 목차](../../README.ko.md)

# Jha §10 (3) · Weight three

**Fully checked in Lean** · [Proof PDF](proof.pdf) · [LaTeX](proof.tex) · [Download ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/jha-weight-three/jha-weight-three.zip) · [Kernel log](verification.txt)

## Result

Take a prime $p>7$ with $p\equiv3\pmod4$. Let $q=(2^{p-1}-1)/p$. Over $\mathbb F_p$, let $Z_a(r)$ sum $j^{-a}$ over $1\le j<p$ with $j\equiv r\pmod4$. Let $X_{rs}$ sum $1/(jk^2)$ over $0<j<k<p$ with residues $r,s$ modulo four. Then

$$
X_{01}+\frac13 X_{00}=-\frac34 qZ_2(1)+\frac{11}{7}Z_3(1).
$$

**Lean scope.** The proof starts from the finite sums and the integer Fermat quotient. The source leaves two residue arguments implicit. This result uses residue 1 for both. At $p=7$, the term with denominator 7 is undefined. Lean verifies the regular formula with $-11Z_3(0)/9$ in its place.

**한국어** · 원문에서 생략된 두 잉여류를 모두 1로 해석했습니다. $p>7$, $p\equiv3\pmod4$에서 원래 식을 검증했고, $p=7$에서는 마지막 항을 $-11Z_3(0)/9$로 바꾼 식을 Lean으로 검증했습니다.

### Relation to Singer and Zhao

[Singer and Zhao, arXiv v1, p. 16](https://arxiv.org/pdf/1512.03691v1#page=16) reported numerical evidence for a weight-three relation at level four. Evaluate their last finite identity on that page at a primitive fourth root $i$ with $i^2=-1$. If $S$ is the left side minus the right side there and $\Delta$ is the same difference in the displayed formula above, then $S=576(1-i)\Delta$ for each prime in scope. This comparison concerns the primitive component. It makes no assertion at $X=1$ or $X=-1$ in the full quotient by $X^4-1$.

Lean proves the comparison directly from the finite sums. It checks the 108 rows with a nonzero coefficient in at least one of the two integer combinations. The comparison does not invoke the vanishing of $\Delta$. The final step uses Theorem 5.1 to obtain $S=0$. Lean also proves that a primitive fourth root satisfying the identity exists in $\mathbb F_{p^2}$.

The [integer certificate](https://github.com/nogongpal-pixel/Mathematical-Research/blob/main/finite-congruences/check/singer_jha.py) uses only the Python 3 standard library. From the extracted ZIP run

~~~sh
python3 -B check/singer_jha.py
python3 -B check/export_singer.py --check
~~~

**선행 관찰** · Singer–Zhao가 2015년 수치로 확인한 식을 원시 4차 단위근에서 평가하면 위 식과 동치입니다. Lean으로 두 식의 차이 사이의 관계, 동치, 유한합 등식과 $\mathbb F_{p^2}$에서의 원시 4차 단위근 존재를 증명했습니다. 첫 명령은 110행에 대한 소행렬식과 정수 계수를 검산하고, 두 번째 명령은 생성한 두 Lean 파일이 저장된 소스와 일치하는지 확인합니다.

## Sources

- [Original question · Jha §8.3 and §10 (3)](https://doi.org/10.5281/zenodo.24769400)
- [Manuscript B · Theorem 5.1 and Proposition 5.3, pp. 12–16](../../finite-congruences/paper/main.pdf) · [Relevant LaTeX](../../finite-congruences/paper/main.tex#L825-L1112)
- [`Four.Weight.weight_three_zmod`](../../finite-congruences/lean/Four/WeightMain.lean#L26-L32)
- [Regular formula at 7 and the residual](../../finite-congruences/lean/Four/SZDelta.lean)
- [Finite sums and color order](../../finite-congruences/lean/Four/SZBridge.lean) · [Comparison and equivalence](../../finite-congruences/lean/Four/SZMain.lean) · [Finite field](../../finite-congruences/lean/Four/SZField.lean)
- [Generate the Lean tables](../../finite-congruences/check/export_singer.py) · [Eight audited statements](Audit.lean)

[Direct evaluation](../../finite-congruences/check/weight3.py) · [Weight four](../jha-weight-four/)

## Reproduce

With Git, Bash and elan installed, run from the repository root. The [audit](Audit.lean) selects this problem’s statements.

~~~sh
(cd finite-congruences/lean && lake exe cache get)
bash problems/check.sh jha-weight-three
~~~

If you downloaded the [standalone package](jha-weight-three.zip), extract it and run `(cd lean && lake exe cache get)` and `bash check.sh` there. The package includes this reading edition, its Lean imports and the replay record. [Verification guide](../README.md)
