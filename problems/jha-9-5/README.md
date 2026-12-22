[All problems](../../README.md) · [한국어 목차](../../README.ko.md)

# Jha · Conjecture 9.5

**Fully checked in Lean** · [Proof PDF](proof.pdf) · [LaTeX](proof.tex) · [Download ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/jha-9-5/jha-9-5.zip) · [Kernel log](verification.txt)

## Result

For each prime $p>5$, the sum of the first $(p-1)/2$ terms below is zero modulo $p$.

$$
T_t=\frac{(-1)^t(566t^2-445t+89)\binom{3t}{t}}
 {t^4(2t-1)(3t-1)\binom{2t}{t}^3},\qquad t\geq 1.
$$

For $p\equiv2\pmod3$, the term at $t=(p+1)/3$ has $3t-1=p$. The factor $p$ cancels against $\binom{p+1}{t}$ in the rationals before reduction. A finite Wilf–Zeilberger identity on two regions reduces the sum to boundary terms that cancel by reflection.

**Lean scope.** The proof checks each denominator after cancellation. It then shows that the reduced sum has numerator divisible by $p$ and denominator prime to $p$. The kernel replay covered 14,662 declarations. Jha’s [Theorem 9.1(2)](https://doi.org/10.5281/zenodo.24769400) gives the Zhao truncation modulo $p^8$. The consequence for Zhao’s series modulo $p^9$ in Corollary 4.3 also uses Jha’s Theorem 9.1(3). That external reduction is outside the Lean proof.

**한국어** · $p>5$인 모든 소수에서 유한합의 기약분자와 분모 조건을 검증했습니다. Jha가 $p^8$까지 증명한 Zhao 급수의 합동식은 이 유한합과 원문의 환원 정리 9.1(3)을 결합해 $p^9$까지 얻습니다.

## Sources

- [Original question · Jha §10 (1) and §9.5](https://doi.org/10.5281/zenodo.24769400)
- [Manuscript A · Theorem 1.2, pp. 1 and 5–6](../../paper/jha-equation-9.pdf) · [Relevant LaTeX](../../paper/main.tex#L330-L450)
- [`Jha.conjecture_9_5`](../../lean/Jha/Congruence.lean#L13-L34) · [Rational cancellation and reduction](../../lean/Jha/CRat.lean)

The same terms occur in [Equation (9)](../jha-equation-9/).

## Reproduce

With Git, Bash and elan installed, run from the repository root. The [audit](Audit.lean) selects this problem’s statements.

~~~sh
(cd lean && lake exe cache get)
bash problems/check.sh jha-9-5
~~~

If you downloaded the [standalone package](jha-9-5.zip), extract it and run `(cd lean && lake exe cache get)` and `bash check.sh` there. The package includes this reading edition, its Lean imports and the replay record. [Verification guide](../README.md)
