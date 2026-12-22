# A counterexample to the sign assertion in Lang’s pressure conjecture

Manuscript H · 22 December 2026 · 4 pages

[한국어 해설](README.ko.md) · [PDF](lang-vi.pdf) · [LaTeX](lang-vi.tex) · [arXiv source](lang-vi-arxiv.zip) · [Complete ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/lang-conjecture-vi/lang-conjecture-vi.zip)

[Exact coefficients](checks/results.txt) · [Lean certificate](lean/README.md) · [Kernel replay](lean/replay.txt)

## Result

In [Section 5 of SciPost Phys. 7, 055 (2019)](https://scipost.org/SciPostPhys.7.4.055/pdf#page=9), Guillaume Lang conjectured that the pressure polynomials for the Lieb–Liniger gas have alternating coefficients. The first violation occurs at $n=12$. The two lowest coefficients are both negative.

$$
P_{12}(0)=-\frac{4630710107386629062656}{432684797065192546875},
\qquad
P'_{12}(0)=-\frac{849982704774990440431616}{112177539979864734375}.
$$

The evaluation at zero reads coefficients of the polynomial. It requires no extrapolation of the physical pressure to zero coupling. The manuscript proves the rational polynomial expansion for sufficiently large positive coupling, the degree $n-1$ for $n>0$, and the leading coefficient in Lang’s equation (33).

**Scope of the original calculation.** In [Conjecture VI and Eqs. (30)–(31)](https://arxiv.org/pdf/1907.04410v4#page=8), Lang reports an expansion through $\gamma^{-20}$ and lists $P_0$ through $P_5$. In (30) the factor multiplying $P_{12}$ is proportional to $\gamma^3/(\gamma+2)^{39}$. The linear and constant terms of $P_{12}$ first contribute at orders $\gamma^{-35}$ and $\gamma^{-36}$, respectively.

## Method and scope

Removing the constant part of the integral kernel gives two triangular moment recurrences. Coefficient extraction in the new variables determines each pressure polynomial. Evaluating the recurrences with dual numbers at $v=1$ supplies the constant and linear terms above.

The [Lean project](lean/) checks 390 entries across the rational tables and their derivatives, the final sums and the [failure of opposite signs](lean/Lang12.lean). The analytic reduction, convergence and uniqueness arguments are in the manuscript. The [Python checker](checks/verify_lang.py) compares all 79 coefficients through $n=12$ using three rational computations.

## Reproduce

From this directory use Python 3.9 or later, Bash and Lean 4.24.0 via elan.

~~~sh
python3 checks/verify_lang.py
(cd lean && lake exe cache get)
bash check.sh
~~~

The complete ZIP includes a manifest for SHA-256 verification. Run pdfLaTeX twice on lang-vi.tex to rebuild the PDF.

The author requested this investigation. OpenAI Codex generated the mathematical arguments, draft, programs and internal checks. Independent peer review and priority remain unconfirmed.
