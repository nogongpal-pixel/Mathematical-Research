# 격자 직각삼각형에서 분할쌍은 몇 개나 실현되는가

**Model ID:** GPT-6 (exact ID unavailable)

2026-12-31 UTC · D022 · [원고](../paper/triangles.pdf) · [LaTeX](../paper/triangles.tex) · [Lean](../lean/MirrorPeriods/Triangles) · [문헌 대조](triangles-literature.ko.md)

## 수치 조건과 다항식

Gräfnitz [arXiv:2503.18661v1](https://arxiv.org/abs/2503.18661v1)의 [정의 1.30](https://arxiv.org/pdf/2503.18661v1#page=16)은 양의 정수 $a,b$의 분할 $\lambda,\mu$를 고른다. 중복을 허용하고 $x=\max\lambda,\ y=\max\mu$라 쓴다. 후보 수 $C(a,b)$는 다음 네 조건을 만족하는 쌍의 수다.

$$
\sum_{p\in\lambda}p^2+\sum_{p\in\mu}p^2=ab+1,\qquad
x\le b,\quad y\le a,\quad x+y\le\max(a,b).
$$

[추측 1.46](https://arxiv.org/pdf/2503.18661v1#page=22)은 이 수의 주기성을 묻는다. 첫 변 고정 시 $b\ge\max(2a,a(a-1))$부터 $C(a,b+a)=C(a,b)$다. 차이 $k>0$ 고정 시 $a>(k+1)^2$부터 $C(a+k,a+2k)=C(a,a+k)$다. 첫 범위는 $a\ge3$, 둘째 범위는 $k\ge2$일 때 최선이다. 두 결과 모두 서로소 가정 없이 성립한다.

[추측 1.32](https://arxiv.org/pdf/2503.18661v1#page=16)의 실현 예측에는 반례가 있다. $t\ge1$일 때 $(3,1)$과 4가 $t$개 들어간 $(4,\ldots,4,3,1,1)$은 $a=4,b=4t+5$에서 조건을 모두 만족한다. 원고 4쪽에서 행과 열의 계수를 비교하면 원점 계수가 0이 된다. 원점은 꼭짓점이므로 모순이다. 이 증명에는 빗변 조건조차 필요 없다. 정의 1.11의 최소 조건 해석과 추측 1.23의 관계도 그 쪽에서 다룬다. Corti–Filip–Petracci의 평활화 성분 대응은 별도 문제다.

## 검증 범위

| 내용 | 검증 위치 |
|---|---|
| 추측 1.46 두 절과 시작점 | [고정된 변](../lean/MirrorPeriods/Triangles/Insertion.lean), [고정된 차이](../lean/MirrorPeriods/Triangles/Diagonal.lean), [시작점의 최적성](../lean/MirrorPeriods/Triangles/Sharp.lean) |
| 임의의 정역 위에서 실현 불가능한 무한족 | [계수 항등식](../lean/MirrorPeriods/Triangles/Jets.lean), [`nonrealizable`](../lean/MirrorPeriods/Triangles/Obstruction.lean) |
| 표수 0에서의 항 개수 하한과 등호 조건 | [`sparse`, `histogram`](../lean/MirrorPeriods/Triangles/Rigidity.lean) |
| $h\ge3,\ 64h^2\le a$이면 $C(a,2a+1)\ge 2^{h-2}$ | [`exponential_lower`](../lean/MirrorPeriods/Triangles/Growth.lean) |

실제 영변이 가능 로랑 다항식의 수 $Z$는 별도로 센다. 원고 4절은 각 변에서 가중 차수를 이용해 분할을 정의하고 변이로 옮기는 법을 증명한다. 선분의 폭이 0인 방향은 따로 다룬다. 5절은 두 주기성을 실제 다항식에 적용한다. 6절 표 1은 $a\ge4$이고 $b\equiv\pm1\bmod a$인 모든 경우를 분류한다. 예를 들어 $C(4,9)$의 후보 가운데 실제 다항식은 5개이고, 충분히 큰 홀수 $b$에서는 $C(4,b)=8$, $Z(4,b)=6$이다. $a\ge5$에서는 $Z(a,2a+1)=4$이고 후보 수는 $\exp(\Theta(\sqrt a))$로 늘어난다.

변이와 다항식의 대응, 분류 및 성장의 상한은 원고에서 증명했다. Lean은 위 표의 형식 명제를 검증했다. 다른 서브에이전트가 증명 계획을 교차 검토했다. 외부 전문가 심사와 최초성 확인은 이루어지지 않았다.
