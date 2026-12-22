# Four leading Laurent coefficients of the massless on-shell ladder box at arbitrary loop order

21 December 2026 · Research draft

[Paper](ladder.pdf) · [LaTeX](ladder.tex) · [arXiv source ZIP](ladder-arxiv.zip) · [Lean proof](lean/README.md) · [Statements and axioms](lean/statements.txt) · [Kernel log](lean/replay.txt) · [Complete ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/ladder-box/ladder-box.zip)

## Result

For each fixed loop count $N\ge1$ and real $x=t/s>0$, the paper gives the first four Laurent coefficients of the massless on-shell planar ladder integral with unit propagator powers in $D=4-2\varepsilon$ dimensions. The conventions follow [Cesinger et al., Eq. (15)](https://arxiv.org/pdf/2611.39615v1#page=3). Their [Appendix A](https://arxiv.org/pdf/2611.39615v1#page=7) gives the patterns through eight loops and conjectures the general formulas.

Set $q=-\varepsilon$ and $C_N=4^N/(N!)^2$. The Schwinger integral is holomorphic on $0<\Re q<1/(2N)$. Equation (1) gives the continuation of $q^{2N}B^{(N)}(x)/C_N$ to zero as a cubic Taylor polynomial plus $q^4g_{N,x}(q)$, with $g_{N,x}$ holomorphic at zero. The coefficient of $q^3$ comes from terms with one or two active spacings.

**Known leading coefficient.** For a one-row fishnet, the fully massless prescription below [Arkani-Hamed, Hillman and Mizera, Eq. (25)](https://arxiv.org/pdf/2202.12296v2#page=7) squares the factor $2^N/(N!\,\varepsilon^N)$. In the normalization of Eq. (15) this gives $C_N\varepsilon^{-2N}$, exactly (A.3). The derivation here also gives the next three coefficients, (A.4)–(A.6), at every loop order.

## Formal statements

| Claim | Lean declaration |
| --- | --- |
| Schwinger integral in the strip and its continuation after multiplying by $q^{2N}$ | [`Ordered.box_strip`](lean/LadderBox/BoxStrip.lean#L12) and [`Ordered.complexBox_half_disk`](lean/LadderBox/BoxStrip.lean#L42) |
| The four coefficients in the original $\varepsilon$ convention, (A.3)–(A.6) | [`Ordered.appendix_A3_A6`](lean/LadderBox/Appendix.lean#L34) |
| Complex expansion in equation (1) of the paper | [`Ordered.equation_one`](lean/LadderBox/Laurent.lean#L32) |
| Real expansion and the boundary integral identity | [`Ordered.four_coefficients`](lean/LadderBox/Main.lean#L35) and [`Ordered.boundary_identity`](lean/LadderBox/Main.lean#L28) |
| Bessel generating function in (20) of Cesinger et al., including the constant term | [`BesselFormal.all_loops`](lean/LadderBox/Appendix.lean#L66) |

In Lean, `Ordered.box n x q` has $N=n+1$ loops. The proof starts from the positive Schwinger integral in Section 1. Deriving that representation from a momentum integral in noninteger dimension and summing an infinite series over loop orders lie outside the claim. The [kernel replay](lean/Replay.lean) rechecks 3,977 declarations in 153 project modules with Lean and mathlib preloaded.

## 한국어 안내

Cesinger 등은 8루프까지 계산한 뒤 (A.3)–(A.6)이 임의의 루프 수에서도 성립한다고 추측했습니다. 이 중 첫 계수 (A.3)은 [Arkani-Hamed 등의 식 (25) 아래 설명](https://arxiv.org/pdf/2202.12296v2#page=7)을 한 행짜리 피시넷에 적용해도 얻을 수 있습니다. 이 원고는 양의 슈윙거 매개변수 적분에서 출발해 뒤의 세 계수까지 모든 정수 $N\ge 1$과 실수 $x>0$에서 유도합니다.

[논문 2쪽](ladder.pdf#page=2)에 주정리가 있고, [11쪽](ladder.pdf#page=11)에 Lean 검증 범위와 AI 사용 내역이 있습니다. 생성함수는 각 차수의 계수별로 증명했습니다. 루프 수에 대한 무한합의 수렴은 주장하지 않습니다.

## Reproduce

Install Git, Bash and [elan](https://github.com/leanprover/elan). Run the following from this directory or the extracted complete ZIP. The ZIP also includes `SHA256SUMS.txt`, which can be checked with `sha256sum -c SHA256SUMS.txt`.

```sh
(cd lean && lake exe cache get)
bash check.sh
```

The [proof guide](lean/README.md) describes the Lean 4.24.0 environment, dependencies and proof structure. The optional Python checks compare the formulas with low-loop results, enumerate the supports through 20 loops and check the coefficient arithmetic symbolically.

```sh
python3 -m pip install -r checks/requirements.txt
python3 checks/check_bds.py
python3 checks/check_supports.py
python3 checks/check_algebra.py
```

To typeset the paper, extract the [source archive](ladder-arxiv.zip) into a clean directory and run the following there with pdfLaTeX.

```sh
export SOURCE_DATE_EPOCH=1797897600 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3; do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode ladder.tex || exit 1
done
```

## Authorship and status

The author requested the investigation. OpenAI Codex generated the derivation, manuscript and verification code and ran the internal checks. The draft has not undergone independent human peer review. This repository makes no priority claim. The [submission metadata](ARXIV.md) accompanies the source package. No arXiv submission has been made.
