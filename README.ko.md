# Mathematical Research · 수학 연구 자료

[English](README.md) · [검증 방법](problems/README.md) · [원고별 다운로드](downloads/README.md) · [18개 문제의 선행 연구와 증명 범위](PRIOR-WORK.md)

정수론, 분할론, 초기하급수, 수리물리, Lean 4 형식 증명

## 문제별 목차

문제 이름을 누르면 명제와 증명 방법, 출처, Lean 정리로 이동합니다. 갈고리 부등식 두 문제는 원고 F에 함께 실었습니다. 원고 C–E와 G–K는 각각 한 문제를 다룹니다. 나머지 항목에는 원고 A와 B의 발췌본을 실었습니다. ZIP에는 PDF, LaTeX, 개별 Lean 프로젝트와 검증 기록이 들어 있습니다.

| 문제 | 핵심 결과 | Lean 검증 | 자료 |
| --- | --- | --- | --- |
| [Andrews–Chan–Kim–Osburn · 식 (4.5)](problems/acko-4-5/README.ko.md) | $k\ge1$일 때 $0\le n<2k-1$이면 $A_k(n)=B_k(n)=0$, $n\ge2k-1$이면 $A_k(n)>B_k(n)$ | [원문의 두 생성함수부터](problems/acko-4-5/verification.txt) | [PDF](problems/acko-4-5/proof.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/acko-4-5/acko-4-5.zip) |
| [Maity–Saikia–Talukdar · 추측 8.7](problems/maity-saikia-talukdar-8-7/) | $t(3528n+B)\equiv0\pmod{512}$, $B\in\{1365,2373,2877\}$ | [조합적 정의부터 전체](problems/maity-saikia-talukdar-8-7/verification.txt) | [PDF](problems/maity-saikia-talukdar-8-7/proof.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/maity-saikia-talukdar-8-7/maity-saikia-talukdar-8-7.zip) |
| [Kalita–Saikia · 추측 6.1](problems/kalita-saikia-6-1/) | $N\equiv3,5\pmod8$에서 $M_k(4N)-M_k(N)$의 나머지(mod 32)와 $N\equiv5\pmod8$, $4\mid k$에서의 합동식(mod 128) | [생성함수부터](problems/kalita-saikia-6-1/verification.txt) | [PDF](problems/kalita-saikia-6-1/proof.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/kalita-saikia-6-1/kalita-saikia-6-1.zip) |
| [Guillaume Lang · 추측 VI](problems/lang-conjecture-vi/README.ko.md) | Lieb–Liniger 압력 다항식의 교대부호 조건을 $n=12$에서 반증 | [유리수 계산 검증](problems/lang-conjecture-vi/lean/) | [PDF](problems/lang-conjecture-vi/lang-vi.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/lang-conjecture-vi/lang-conjecture-vi.zip) |
| [He–Li–Yang · A₃ 심벌](problems/a3-symbols/README.ko.md) | 첫 글자를 제한한 적분 가능 심벌의 모든 무게별 차원 | [전체](problems/a3-symbols/lean/replay.txt) | [PDF](problems/a3-symbols/a3.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/a3-symbols/a3-symbols.zip) |
| [Rogers–Ramanujan · 갈고리 부등식](problems/hook-bias/#rogers-ramanujan) | $t\ge 3$을 고정하면 충분히 큰 $n$에서 $r_{1,t}(n)<r_{2,t}(n)$ | [1-갈고리 극한 가정](problems/hook-bias/lean/replay.txt) | [PDF](problems/hook-bias/paper/HookBias.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/hook-bias/hook-bias.zip) |
| [Little Göllnitz · 갈고리 부등식](problems/hook-bias/#little-göllnitz) | $t\ge 3$을 고정하면 충분히 큰 $n$에서 $g_{1,t}(n)<g_{2,t}(n)$ | [1-갈고리 극한 가정](problems/hook-bias/lean/replay.txt) | [PDF](problems/hook-bias/paper/HookBias.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/hook-bias/hook-bias.zip) |
| [파인만 래더 박스 · (A.3)–(A.6)](problems/ladder-box/) | 슈윙거 적분에서 모든 양의 정수 루프 수에 대한 로랑 전개 첫 네 계수 유도 | [전체](problems/ladder-box/lean/statements.txt) | [PDF](problems/ladder-box/ladder.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/ladder-box/ladder-box.zip) |
| [Dousse–Kim · 추측 7.2](problems/dousse-kim-7-2/) | 오버파티션 가우스 다항식의 계수열이 $t=1$에서 단봉임을 증명 | [전체](problems/dousse-kim-7-2/Lean/logs/replay.txt) | [PDF](problems/dousse-kim-7-2/paper/DK72.pdf) · [한국어 해설](problems/dousse-kim-7-2/paper/DK72-ko.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/dousse-kim-7-2/dousse-kim-7-2.zip) |
| [Dousse–Kim · 추측 4.4](problems/dousse-kim-4-4/) | 모든 양의 정수 $n$에서 제한된 오버파티션 수의 단조성 | [전체](problems/dousse-kim-4-4/verification.txt) | [PDF](problems/dousse-kim-4-4/proof.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/dousse-kim-4-4/dousse-kim-4-4.zip) |
| [Jha 추측 9.5](problems/jha-9-5/) | 소수에 대한 유한합의 합동식 | [전체](problems/jha-9-5/verification.txt) | [PDF](problems/jha-9-5/proof.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/jha-9-5/jha-9-5.zip) |
| [Jha 식 (9)](problems/jha-equation-9/) | 무한급수의 수렴과 합 | [전체](problems/jha-equation-9/verification.txt) | [PDF](problems/jha-equation-9/proof.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/jha-equation-9/jha-equation-9.zip) |
| [Jha §10 (3) 가중치 3](problems/jha-weight-three/) | 레벨 4의 이중 조화합 관계식 ($p>7$, $p\equiv3\pmod4$) | [전체](problems/jha-weight-three/verification.txt) | [PDF](problems/jha-weight-three/proof.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/jha-weight-three/jha-weight-three.zip) |
| [Jha §10 (3) 가중치 4](problems/jha-weight-four/) | 모든 소수 $p>5$에서 이중합 한 식, 삼중합 두 식과 사영 랭크 증가 | [전체](problems/jha-weight-four/verification.txt) | [PDF](problems/jha-weight-four/proof.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/jha-weight-four/jha-weight-four.zip) |
| [Jha §10 (4) 소수 거듭제곱](problems/jha-prime-powers/) | Guillera 급수 VII·VIII·IX의 절단합 | [전체](problems/jha-prime-powers/verification.txt) | [PDF](problems/jha-prime-powers/proof.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/jha-prime-powers/jha-prime-powers.zip) |
| [Ni 추측 3.1](problems/ni-3-1/) | Appell 이중합의 원분다항식 제곱 합동식 | [전체](problems/ni-3-1/verification.txt) | [PDF](problems/ni-3-1/proof.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/ni-3-1/ni-3-1.zip) |
| [Guo–Schlosser 추측 3](problems/guo-schlosser-3/) | 두 상한에 대한 반례 ($n=12,27$) | [반례 검증](problems/guo-schlosser-3/verification.txt) | [PDF](problems/guo-schlosser-3/proof.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/guo-schlosser-3/guo-schlosser-3.zip) |
| [Guo–Schlosser 원시근 정리](problems/guo-schlosser-fourth-power/) | 두 상한에 대한 $\Phi_n(q)^4$ 합동식과 소수에서의 $p^4$ 합동식 | [전체](problems/guo-schlosser-fourth-power/verification.txt) | [PDF](problems/guo-schlosser-fourth-power/proof.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/guo-schlosser-fourth-power/guo-schlosser-fourth-power.zip) |

식 (4.5)의 $A_k(n)$과 $B_k(n)$은 원문의 두 생성함수로 정의합니다. 두 금지 조건이 같은 크기를 가리킬 때 그 크기를 한 번만 제외하면 결과가 달라집니다. 이 해석에서는 $k=1$, $n=45$일 때 [두 개수의 차이](problems/acko-4-5/strings.txt)가 $-5$입니다.

[원고 B 명제 5.3](finite-congruences/paper/main.pdf#page=14)에서 가중치 3 식을 Singer–Zhao가 수치로 관찰한 식의 원시 4차 단위근 성분과 비교합니다. [두 식의 동치와 해당 성분의 등식](finite-congruences/lean/Four/SZMain.lean), [유한체에서의 원시근 존재](finite-congruences/lean/Four/SZField.lean), [$p=7$의 별도 식](finite-congruences/lean/Four/SZDelta.lean)을 모두 Lean으로 검증했습니다. [정수 증명서](finite-congruences/check/singer_jha.py)로 소행렬식도 검산할 수 있습니다.

**전체**는 명시된 조건에서 핵심 명제를 검증했다는 뜻입니다. 검증 열을 누르면 정리의 정확한 타입과 가정을 볼 수 있습니다.

$n$이 소수이면 Guo–Schlosser 추측 3의 법은 $[n]\Phi_n(q)^3=\Phi_n(q)^4$입니다. 합성수에서는 기약분자가 원분다항식의 네제곱으로 나누어떨어져도 추가 인수 $[n]/\Phi_n(q)$에 대한 조건이 깨질 수 있습니다.

## 원고 전체

- **A · Jha의 π⁴ 급수와 유한합 합동식** — [PDF](paper/jha-equation-9.pdf) · [LaTeX](paper/main.tex) · [Lean](lean/) · [두 번째 증명 검산](secondary/)
- **B · 원분다항식 합동식, 소수 거듭제곱 절단합과 조화합** — [PDF](finite-congruences/paper/main.pdf) · [LaTeX](finite-congruences/paper/main.tex) · [Lean](finite-congruences/lean/) · [소수 거듭제곱 증명](problems/jha-prime-powers/lean/) · [별도 검산](finite-congruences/check/)
- **C · Dousse–Kim의 오버파티션 단조성 추측** — [PDF](problems/dousse-kim-4-4/proof.pdf) · [LaTeX](problems/dousse-kim-4-4/proof.tex) · [Lean](dousse-kim/lean/) · [검증 기록](problems/dousse-kim-4-4/verification.txt)
- **D · 오버파티션 가우스 다항식의 단봉성** — [PDF](problems/dousse-kim-7-2/paper/DK72.pdf) · [한국어 해설](problems/dousse-kim-7-2/paper/DK72-ko.pdf) · [LaTeX](problems/dousse-kim-7-2/paper/DK72.tex) · [Lean](problems/dousse-kim-7-2/Lean/) · [커널 검증 기록](problems/dousse-kim-7-2/Lean/logs/replay.txt)
- **E · 임의의 루프 수에서 질량 없는 온셸 래더 박스의 로랑 전개 첫 네 계수** — [PDF](problems/ladder-box/ladder.pdf) · [LaTeX](problems/ladder-box/ladder.tex) · [arXiv ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/ladder-box/ladder-arxiv.zip) · [Lean](problems/ladder-box/lean/) · [커널 검증 기록](problems/ladder-box/lean/replay.txt)
- **F · 로저스–라마누잔과 작은 괼니츠 항등식의 갈고리 부등식** — [PDF](problems/hook-bias/paper/HookBias.pdf) · [LaTeX](problems/hook-bias/paper/main.tex) · [arXiv ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/hook-bias/hook-bias-arxiv.zip) · [Lean](problems/hook-bias/lean/) · [검증 기록](problems/hook-bias/lean/replay.txt) · [한국어 감수 보고서](problems/hook-bias/audit/review-ko.md)
- **G · 펜타 래더의 첫 글자 조건을 만족하는 적분 가능 A₃ 심벌의 차원** — [PDF](problems/a3-symbols/a3.pdf) · [LaTeX](problems/a3-symbols/a3.tex) · [arXiv ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/a3-symbols/a3-arxiv.zip) · [Lean](problems/a3-symbols/lean/) · [커널 검증 기록](problems/a3-symbols/lean/replay.txt) · [한국어 해설](problems/a3-symbols/README.ko.md)
- **H · Lang의 압력 다항식 추측 중 교대부호 조건의 반례** — [PDF](problems/lang-conjecture-vi/lang-vi.pdf) · [LaTeX](problems/lang-conjecture-vi/lang-vi.tex) · [arXiv ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/lang-conjecture-vi/lang-vi-arxiv.zip) · [Lean](problems/lang-conjecture-vi/lean/) · [계수 목록](problems/lang-conjecture-vi/checks/results.txt) · [커널 검증 기록](problems/lang-conjecture-vi/lean/replay.txt) · [한국어 해설](problems/lang-conjecture-vi/README.ko.md)
- **I · 오버파티션 튜플에서 빠진 정수 개수의 홀짝 편향을 $N$과 $4N$에서 비교** — [PDF](problems/kalita-saikia-6-1/proof.pdf) · [LaTeX](problems/kalita-saikia-6-1/proof.tex) · [arXiv ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/kalita-saikia-6-1/kalita-saikia-arxiv.zip) · [Lean](problems/kalita-saikia-6-1/lean/) · [커널 검증 기록](problems/kalita-saikia-6-1/verification.txt)
- **J · 홀수 차이에 제한이 있는 오버파티션의 법 512 합동식 세 개** — [PDF](problems/maity-saikia-talukdar-8-7/proof.pdf) · [LaTeX](problems/maity-saikia-talukdar-8-7/proof.tex) · [arXiv ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/maity-saikia-talukdar-8-7/mst87-arxiv.zip) · [Lean](problems/maity-saikia-talukdar-8-7/lean/) · [커널 검증 기록](problems/maity-saikia-talukdar-8-7/verification.txt) · [한국어 해설](problems/maity-saikia-talukdar-8-7/README.ko.md)
- **K · Andrews–Chan–Kim–Osburn 오버파티션 급수의 양의 계수 전개** — [PDF](problems/acko-4-5/proof.pdf) · [LaTeX](problems/acko-4-5/proof.tex) · [arXiv ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/acko-4-5/acko-arxiv.zip) · [Lean](problems/acko-4-5/lean/) · [커널 검증 기록](problems/acko-4-5/verification.txt) · [한국어 해설](problems/acko-4-5/README.ko.md)

## 연구 노트

**[90도 회전대칭 N-퀸 해의 중앙 삽입 조건](problems/n-queens-insertion/README.ko.md)** · Jeongmu Ryu

짝수 크기의 회전대칭 해를 확대할 수 있는 필요충분조건을 증명합니다. 12×12에서 실패하는 예와 13×13의 별도 해를 Lean으로 검증했습니다.

[PDF](problems/n-queens-insertion/proof.pdf) · [LaTeX](problems/n-queens-insertion/proof.tex) · [Lean](problems/n-queens-insertion/lean/QueensInsertion.lean) · [검증 기록](problems/n-queens-insertion/verification.txt) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/n-queens-insertion/n-queens-insertion.zip)

**[중앙 삽입으로 만드는 90도 회전대칭 N-퀸 해](problems/n-queens-universal/README.ko.md)** · Jeongmu Ryu

모든 $k\ge4$에서 중앙 삽입에 성공하는 $4k\times4k$ 배치를 구성합니다. 12×12와 13×13의 별도 해를 더해 아렌스의 존재 문제인 Hexagon 18번 1항을 증명합니다.

[PDF](problems/n-queens-universal/proof.pdf) · [LaTeX](problems/n-queens-universal/proof.tex) · [Lean](problems/n-queens-universal/lean/Universal.lean) · [검증 기록](problems/n-queens-universal/verification.txt) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/n-queens-universal/n-queens-universal.zip)

**[90도 회전대칭 N-퀸 해의 성장률](problems/n-queens-growth/README.ko.md)** · Jeongmu Ryu

Hexagon 18번 2항을 다룹니다. $n=4k,4k+1$에서 해의 개수와 이를 $2^k$로 나눈 수의 정규화된 $k$제곱근이 각각 격자 상수와 그 절반으로 수렴함을 Lean으로 검증했습니다. 일반 N-퀸과의 비교에는 Simkin의 연구를 인용합니다.

[PDF](problems/n-queens-growth/proof.pdf) · [LaTeX](problems/n-queens-growth/main.tex) · [Lean](problems/n-queens-growth/lean/Main.lean) · [검증 기록](problems/n-queens-growth/lean/verification.txt) · [한국어 증명](problems/n-queens-growth/lean/Proof.ko.md) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/n-queens-growth/n-queens-growth.zip)

**[4차 K3 곡면의 모서리 중점과 로그 오차](problems/k3-midpoint/K3Lean/README.ko.md)**

이산 확장의 세 점 오차 조합에서 로그 계수 $-1/(2\pi)$를 Lean으로 증명했습니다. 두 점은 격자 밖에 있어 중점 하나의 극한은 아직 미해결입니다.

[영문 논문](problems/k3-midpoint/K3-midpoint-v3-en.pdf) · [한국어 보고서](problems/k3-midpoint/K3-midpoint-v3.pdf) · [영문 LaTeX](problems/k3-midpoint/K3-midpoint-v3-en.tex) · [한국어 LaTeX](problems/k3-midpoint/K3-midpoint-v3.tex) · [Lean](problems/k3-midpoint/K3Lean/K3/Extension.lean) · [검증 기록](problems/k3-midpoint/K3Lean/audit/status.txt) · [한영 소스 ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/k3-midpoint/K3-Lean-v3-bilingual-source.zip) · [증명항 ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/k3-midpoint/K3-Lean-v3.zip)

## 거울대칭과 Lean 4

[연구 초안 6편과 검증 범위](problems/mirror-periods/README.ko.md) · [격자 삼각형 논문](problems/mirror-periods/paper/triangles.pdf) · [문헌 조사 기록](problems/mirror-periods/survey/README.ko.md) · [검증 기록](problems/mirror-periods/lean/audit/status.txt)

## 한 문제만 다시 검증하기

[전체 커널 검증 기록](verification/)에서 12개 프로젝트의 검증 범위, 소스 해시, 재현 명령 및 남은 가정을 확인할 수 있습니다.

Git, Bash, [elan](https://github.com/leanprover/elan)을 설치합니다. **Dousse–Kim 7.2** 전체 ZIP을 푼 폴더에서는 다음 명령을 실행합니다.

~~~sh
sha256sum -c SHA256SUMS
cd Lean
lake exe cache get
bash check.sh
~~~

Lean 전용 ZIP은 이미 Lean 프로젝트 폴더이므로 위에서 `cd Lean`을 생략합니다. [한국어 안내](problems/dousse-kim-7-2/README-ko.md)에서 증명과 검증 범위를 확인할 수 있습니다.

**갈고리 부등식 두 문제**의 전체 ZIP을 풀고 아래 명령을 실행합니다. 합동 조건 쪽 일반 극한은 외부 점근식 없이 증명했습니다. 두 최종 부등식과 상극한은 각각 원 논문의 1-갈고리 극한을 가정합니다.

~~~sh
sha256sum -c SHA256SUMS
cd lean
lake exe cache get
lake env bash check.sh
~~~

**Andrews–Chan–Kim–Osburn (4.5)**의 전체 ZIP을 푼 폴더에서는 다음 명령을 실행합니다. 마지막 명령은 Lean 검증과 별도로 금지한 크기가 겹치는 경우의 두 해석을 $k=1$, $n=45$에서 비교합니다. [실행 결과](problems/acko-4-5/strings.txt)도 함께 제공합니다.

~~~sh
sha256sum -c SHA256SUMS.txt
(cd lean && lake exe cache get)
bash lean/check.sh
python3 -B check_strings.py
~~~

다른 문제의 ZIP을 푼 폴더에서는 아래 명령을 실행합니다.

~~~sh
(cd lean && lake exe cache get)
bash check.sh
~~~

저장소 전체를 복제한 경우 각 문제 페이지의 명령을 사용합니다. 원고 A–K의 Lean 프로젝트 12개 모두 Lean과 Mathlib 4.24.0을 사용합니다. N-퀸 연구 노트는 Lean 4.19.0의 표준 라이브러리만 사용합니다. [소수 거듭제곱의 증명과 검증 기록](problems/jha-prime-powers/)은 별도 프로젝트에 있습니다.

저자 Jeongmu RYU의 요청으로 OpenAI Codex가 수학적 논증, 논문, Lean 증명과 검증 스크립트를 작성했습니다. 원고와 발췌본은 연구 초안입니다. 커널 검증이 독립적인 동료 심사나 우선권을 보증하지는 않습니다.
