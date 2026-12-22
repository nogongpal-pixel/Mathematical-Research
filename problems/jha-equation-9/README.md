[All problems](../../README.md) · [한국어 목차](../../README.ko.md)

# Jha · Equation (9)

**Fully checked in Lean** · [Proof PDF](proof.pdf) · [LaTeX](proof.tex) · [Download ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/jha-equation-9/jha-equation-9.zip) · [Kernel log](verification.txt)

## Result

$$
T_t=\frac{(-1)^t(566t^2-445t+89)\binom{3t}{t}}
 {t^4(2t-1)(3t-1)\binom{2t}{t}^3},\qquad t\geq 1.
$$

The series converges absolutely and satisfies

$$
\sum_{t=1}^{\infty} T_t=-\frac{2\pi^4}{5}.
$$

The first proof sums a differentiated Wilf–Zeilberger identity. The second derives this sum from [Shalev’s earlier four-parameter identity, Theorem 3.1(ii)](https://arxiv.org/pdf/2610.04770v1#page=5) by Laurent coefficient extraction and a telescoping correction.

**Lean scope.** The theorem `Jha.equation_nine` uses the real `HasSum` predicate. Its consequence `Jha.equation_nine.summable.abs` gives absolute convergence. The paper also derives this by the ratio test. The kernel replay for the first proof covered 47,435 declarations. A separate symbolic check verifies the substitutions and telescoping correction for the second proof.

**한국어** · 첫 번째 증명으로 무한급수의 합을 검증했고, 실수 급수의 절대수렴도 이 정리에서 따라옵니다. 두 번째 증명에서 사용한 다항식 대입과 망원합 계산은 별도로 검산했습니다.

## Sources

- [Original question · Jha §10 (2) and Equation (9)](https://doi.org/10.5281/zenodo.24769400)
- [Manuscript A · Theorem 1.1, pp. 1–5](../../paper/jha-equation-9.pdf) · [Relevant LaTeX](../../paper/main.tex#L47-L75)
- [`Jha.equation_nine`](../../lean/Jha.lean#L11-L22)

[First proof](../../paper/main.tex#L96-L225) · [Second proof](../../paper/main.tex#L227-L328) · [Supplementary algebra check](../../secondary/) · [Finite analogue](../jha-9-5/)

## Reproduce

With Git, Bash and elan installed, run from the repository root. The [audit](Audit.lean) selects this problem’s statements.

~~~sh
(cd lean && lake exe cache get)
bash problems/check.sh jha-equation-9
~~~

If you downloaded the [standalone package](jha-equation-9.zip), extract it and run `(cd lean && lake exe cache get)` and `bash check.sh` there. The package includes this reading edition, its Lean imports and the replay record. [Verification guide](../README.md)
