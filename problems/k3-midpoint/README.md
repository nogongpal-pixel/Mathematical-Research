# Logarithmic error near an edge midpoint of the quartic K3 SYZ base

[English paper, 12 pages](K3-midpoint-v3-en.pdf) · [English LaTeX](K3-midpoint-v3-en.tex) · [한국어 보고서](K3-midpoint-v3.pdf) · [한국어 LaTeX](K3-midpoint-v3.tex) · [한국어 해설](K3Lean/README.ko.md) · [Lean sources](K3Lean/K3/) · [Verification record](K3Lean/audit/status.txt)

**Research note, V3.** The three-point limit below is proved in Lean. The coefficient at the midpoint alone is still open in this work.

## Result

Let $B$ be the boundary of the standard simplex in $\mathbb R^4$ and $B_k=B\cap k^{-1}\mathbb Z^4$. Choose weights $f_k$ with minimum zero so that the minimizers in

$$
U_k(y)=\min_{\alpha\in B_k}(2\alpha\cdot y+f_k(\alpha))
$$

divide $B$ into cells of equal area. Set $V_k(x)=\max_{y\in B}(U_k(y)-2x\cdot y)$ and $V=\lim_k V_k$. This extension agrees with $f_k$ on the grid.

For $k=6\cdot 2^r$, put $h=1/k$, $x(u)=((1-u)/2,(1-u)/2,u,0)$ and $E_k(u)=V_k(x(u))-V(x(u))$. The theorem [K3.Edge.contrast_limit](K3Lean/K3/Extension.lean) gives

$$
\lim_{r\to\infty}\frac{k^2}{\log k}
\left(\frac{E_k(0)+E_k(h)}{2}-E_k(h/2)\right)
=-\frac{1}{2\pi}.
$$

The [first affine interval](K3Lean/K3/FirstRow.lean) and the [continuum expansion](K3Lean/K3/Bending.lean) determine this limit. It gives a logarithmic lower bound for the maximum error of the extension on the boundary. Only $x(0)$ lies on the [degree-$k$ grid](K3Lean/K3/OffGrid.lean). The three-point difference cancels the height of the discrete potential, so it does not determine the limit for $E_k(0)$ alone.

The [comparison argument](K3Lean/K3/Comparison.lean) derives the single-point limit under two uniform flow estimates. See the [remaining hypotheses](K3Lean/audit/conclusions.log) and the [precise target](K3Lean/K3/Midpoint.lean). The earlier V2 manuscript is a proposed argument. The [shifted Taylor calculation](K3Lean/notes/Shift.md) is supplementary and has not been formalized.

## Downloads and verification

- [Bilingual source ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/k3-midpoint/K3-Lean-v3-bilingual-source.zip) includes the English paper, Korean report, both LaTeX sources, Lean project and verification records.
- [Full V3 ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/k3-midpoint/K3-Lean-v3.zip) includes the compressed proof export for offline replay. This original archive predates the English paper.
- [Original V3 source ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/k3-midpoint/K3-Lean-v3-source.zip) includes the reports, Lean source, audit scripts and logs.
- [Distribution checksums](../SHA256SUMS.txt) cover all three archives, both V3 PDFs and the English LaTeX source.

With Lean 4.35.0, Bash and Python 3.9+ installed, extract the full ZIP and run these commands from its root.

~~~sh
cd K3Lean
bash verify.sh --replay
bash crosscheck.sh
~~~

To build from a clone or either source ZIP, run the following from the directory containing K3Lean. The first build needs the pinned dependencies and Mathlib cache.

~~~sh
cd K3Lean
bash verify.sh
~~~

The [recorded replay](K3Lean/audit/kernel.log) starts with an empty kernel environment. The [1,431 public theorem declarations](K3Lean/audit/theorems.txt) include generated equations and conditional theorems. Their [axiom report](K3Lean/audit/axioms.log) lists only `propext`, `Classical.choice` and `Quot.sound`. The same export passed [leanchecker-paranoid](K3Lean/audit/paranoid.log) and [Nanoda](K3Lean/audit/nanoda.log).

## Typeset the English paper

Run the following twice in this directory with TeX Live, including TikZ and the Palatino math fonts. The figure and bibliography are in the source file.

~~~sh
pdflatex -no-shell-escape -halt-on-error K3-midpoint-v3-en.tex
~~~

**Model ID:** GPT-6 (exact ID unavailable)

## References

The problem is motivated by [Berglund et al., Conjecture 6.1](https://arxiv.org/abs/2612.10751v1). The finite problem uses the included [Posture](https://github.com/mirjanic/posture/tree/8418e8c2e27ad3e542f5a0f77d1ef2a3053a96ef/lean/Posture) sources under their [MIT license](K3Lean/Posture/LICENSE).
