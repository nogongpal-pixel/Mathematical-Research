[All problems](../../README.md) · [한국어 목차](../../README.ko.md)

# Jha §10 (3) · Weight three

**Fully checked in Lean** · [Proof PDF](proof.pdf) · [LaTeX](proof.tex) · [Download ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/jha-weight-three/jha-weight-three.zip) · [Kernel log](verification.txt)

## Result

Take a prime $p>7$ with $p\equiv3\pmod4$. Let $q=(2^{p-1}-1)/p$. Over $\mathbb F_p$, let $Z_a(r)$ sum $j^{-a}$ over $1\le j<p$ with $j\equiv r\pmod4$. Let $X_{rs}$ sum $1/(jk^2)$ over $0<j<k<p$ with residues $r,s$ modulo four. Then

$$
X_{01}+\frac13 X_{00}=-\frac34 qZ_2(1)+\frac{11}{7}Z_3(1).
$$

**Lean scope.** The proof starts from the finite sums and the integer Fermat quotient. The source leaves two residue arguments implicit. This result uses residue 1 for both. The variant at $p=7$ appears only in the written proof.

**한국어** · 원문에서 생략된 두 잉여류를 모두 1로 해석했습니다. $p>7$, $p\equiv3\pmod4$인 경우를 검증했고, $p=7$의 별도 식은 글로 증명했습니다.

## Sources

- [Original question · Jha §8.3 and §10 (3)](https://doi.org/10.5281/zenodo.24769400)
- [Manuscript B · Theorem 5.1, pp. 12–14](../../finite-congruences/paper/main.pdf) · [Relevant LaTeX](../../finite-congruences/paper/main.tex#L783-L955)
- [`Four.Weight.weight_three_zmod`](../../finite-congruences/lean/Four/WeightMain.lean#L26-L32)

[Direct evaluation](../../finite-congruences/check/weight3.py) · [Weight four](../jha-weight-four/)

## Reproduce

With Git, Bash and elan installed, run from the repository root. The [audit](Audit.lean) selects this problem’s statements.

~~~sh
(cd finite-congruences/lean && lake exe cache get)
bash problems/check.sh jha-weight-three
~~~

If you downloaded the [standalone package](jha-weight-three.zip), extract it and run `(cd lean && lake exe cache get)` and `bash check.sh` there. The package includes this reading edition, its Lean imports and the replay record. [Verification guide](../README.md)
