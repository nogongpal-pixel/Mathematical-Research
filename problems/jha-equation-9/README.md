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

The first proof sums a differentiated Wilf–Zeilberger identity. The second extracts a coefficient from Shalev’s identity.

**Lean scope.** The real HasSum theorem verifies convergence and the value by the first route. The paper proves absolute convergence by the ratio test. The symbolic calculation for the second route is a separate check.

**한국어** · 첫 번째 증명으로 무한급수의 수렴과 값을 검증했습니다. 절대수렴 판정과 두 번째 증명의 대수 계산은 별도로 다룹니다.

## Sources

- [Original question · Jha §10 (2) and Equation (9)](https://doi.org/10.5281/zenodo.24769400)
- [Manuscript A · Theorem 1.1, pp. 1–5](../../paper/jha-equation-9.pdf) · [Relevant LaTeX](../../paper/main.tex#L47-L73)
- [`Jha.equation_nine`](../../lean/Jha.lean#L11-L22)

[First proof](../../paper/main.tex#L94-L220) · [Second proof](../../paper/main.tex#L222-L323) · [Supplementary algebra check](../../secondary/) · [Finite analogue](../jha-9-5/)

## Reproduce

With Git, Bash and elan installed, run from the repository root. The [audit](Audit.lean) selects this problem’s statements.

~~~sh
(cd lean && lake exe cache get)
bash problems/check.sh jha-equation-9
~~~

If you downloaded the [standalone package](jha-equation-9.zip), extract it and run `(cd lean && lake exe cache get)` and `bash check.sh` there. The package includes this reading edition, its Lean imports and the replay record. [Verification guide](../README.md)
