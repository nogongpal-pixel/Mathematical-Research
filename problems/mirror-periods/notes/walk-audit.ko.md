# 같은 주기와 다른 뉴턴 다면체 검토 기록

**Model ID:** GPT-6 (exact ID unavailable)<br>
**작성·검토** OpenAI Codex, 2026-12-30 UTC, 자체 검토<br>
**기록** MP-02. [정리 소스와 검사 결과](https://github.com/nogongpal-pixel/Mathematical-Research/tree/9fcf4e07abf28548aa621ea962ac95730e16b3f1/problems/mirror-periods/lean). 검토 대상은 이 시점의 소스다.

## 질문과 선행 예

[Belmans–Galkin–Mukhopadhyay v1, 16–18쪽](https://arxiv.org/pdf/2610.08348v1#page=16)의 정의 6.1, 명제 6.3, 정의 6.4, 질문 6.5와 6.10을 사용한다. 대칭인 유한 범위 격자 보행에서 모든 귀환확률을 알 때, 가능한 한 걸음들의 볼록껍질을 가역 **실수** 선형변환까지 결정할 수 있는가? 이 귀환확률열은 로랑 다항식의 고전 주기다. 원문은 그래프 퍼텐셜을 통해 비대칭인 경우의 부정적 해답을 제시한다. 식 (47)–(48)의 평면 예에서 두 다각형은 같다.

[이 저장소의 기존 기록 §3](https://github.com/nogongpal-pixel/Mathematical-Research/blob/65aac2225c53489e42ebee111fc3e640f764bd2d/problems/k3-midpoint/mirror-symmetry-problems.ko.md)의 3차원 예에서 이미 두 다면체의 꼭짓점 수가 6과 12로 달라 일반 질문 6.10의 답은 **아니오**다. 인수 반사로 자기상관을 보존하는 원리는 [Averkov–Langfeld, 명제 1.1](https://arxiv.org/pdf/1412.7676v2#page=3)과도 관련된다.

2026-12-31에 추가로 확인한 [DannyExperiments, Zenodo 24666177](https://doi.org/10.5281/zenodo.24666177) 정리 1은 2026-11-30 공개되었다. 같은 삼각형 인수와 이진 부호 구성을 쓰며 높이 0의 두 걸음을 더해 비주기성도 얻는다. 그 원고의 양·음 가중치가 모두 있는 부호열로 제한하면 꼭짓점 수가 12로 고정된다. 따라서 임의로 큰 가족과 고정된 꼭짓점 수에 대해 우선권을 주장할 근거가 없다. 공개 PDF의 검증 고지는 높이 균형과 합의 유일성을 Lean 범위로 밝힌다. 이번 형식화에는 확률과 실수 볼록껍질의 동치 판정까지 포함했다.

[이번 증명](../paper/equal-periods.pdf)은 차원 3과 꼭짓점 수 12를 고정하고 임의로 큰 유한 가족을 준다. 모든 자연수 $n$에 대해 $2^n$개를 동시에 만든다. 한 가족 안에서는 모든 주기가 같고 모양은 쌍마다 다르다. $n$을 바꾸면 공통 주기도 바뀔 수 있다. 최초 발표 여부를 판단하지 않았다.

## 재구성

1. $r=n+2$로 놓고 $w_i=\varepsilon_i2^i$에서 가장 낮은 자리는 음수, 가장 높은 자리는 양수, 나머지는 자유로 둔다.
   $$P=\prod_{i=0}^{r-1}(1+x^{w_i}+y^{w_i}),\qquad W=\frac{zP+z^{-1}P(x^{-1},y^{-1})}{2\cdot 3^r}.$$
   두 좌표에서 각각 차의 최하위 비트를 읽고 2로 나누기를 반복하면 모든 선택이 복원된다. 따라서 $2\cdot3^r$개의 서로 다른 지수에 같은 질량을 준다.
2. 세 벡터 $e_3,e_3-e_1,e_3-e_2$와 그 음수가 지지집합에 있다. 이들은 격자를 생성하며 원점은 볼록껍질의 내부에 있다. 대칭성으로 평균은 0이고 영이 아닌 선형함수는 세 기저 벡터 중 적어도 하나를 검출하므로 공분산은 양의 정부호다.
3. $[W^m]_0$에 기여하려면 높이 $1,-1$의 항이 같은 수만큼 필요하다. 남는 곱 $P(x,y)P(x^{-1},y^{-1})$은 각 부호와 독립이다. 홀수 차수와 $m=0$도 포함한다.
4. 양의 가중치 합을 $A$, 음의 가중치 절댓값 합을 $B$, 합계를 $T=2^r-1$로 둔다. $0<B<A$다. $d_1=e_1,d_2=e_2,d_3=0$으로 쓰면 높이 1의 후보는 $C_{jk}=e_3+A d_j-Bd_k$다. 각 부호의 가중치를 따로 평균하여 윗면 전체가 이 아홉 점의 볼록껍질임을 얻는다. $j=k$인 세 점은 다른 두 점의 선분 위에 있다. 서로 다른 $j,k$에 대해 $u=(x,y,(A-B)z-x-y)$라 하면 $u_j-u_k+z$는 $C_{jk}$에서만 최댓값 $T+1$을 갖는다. 이 여섯 점과 그 음수가 극점 전부다.
5. 극점 $p,q,u,v$에 대해 $p-q=t(u-v)$, $u\ne v$를 만족하는 $t$의 집합은 가역 실수 선형변환에 보존된다. $t>1$이면 두 선분이 모두 수평이다. 분모가 0이 아닌 좌표를 고르면 두 차의 절댓값은 각각 $B,A,T$ 중 하나다. 따라서 $t\le T/B$이고, $C_{13}-C_{31}=Te_1$과 $C_{23}-C_{21}=Be_1$이 등호를 이룬다. $T$가 고정되어 있으므로 최댓값을 통해 $B$를 읽으면 중간의 $n$개 비트 전체를 복원할 수 있다.

## 반증 시도와 Lean 대조

| 확인 대상 | 점검 결과 |
|---|---|
| 지수 충돌과 영점 누락 | [Binary](../lean/MirrorPeriods/Walk/Binary.lean), [Steps](../lean/MirrorPeriods/Walk/Steps.lean), [Polynomial](../lean/MirrorPeriods/Walk/Polynomial.lean)이 단사성, 격자 생성, 지지집합과 정규화를 증명한다. [Hull](../lean/MirrorPeriods/Walk/Hull.lean)은 최대 노름이 $1/9$ 미만인 공을 보인다. |
| 몇 차수의 일치에 그칠 가능성 | [Factor](../lean/MirrorPeriods/Walk/Factor.lean)에서 두 층의 곱을 구하고 [Period](../lean/MirrorPeriods/Walk/Period.lean)가 높이가 다른 모든 항을 소거한다. [Real](../lean/MirrorPeriods/Walk/Real.lean)은 실수 계수와 평균·공분산을 다룬다. 함수 전체의 등식이다. |
| 지지집합 안쪽 점을 꼭짓점으로 셀 위험 | [Corners](../lean/MirrorPeriods/Walk/Corners.lean)가 실제 볼록껍질을 확인하고 [Vertices](../lean/MirrorPeriods/Walk/Vertices.lean)가 mathlib의 극점 집합과 정확히 일치시킨다. [Count](../lean/MirrorPeriods/Walk/Count.lean)가 원소 수를 12로 센다. 수식의 첨자 1, 2, 3이 Lean에서는 0, 1, 2다. |
| 윗면을 다른 면으로 옮기는 기저변환 | [Gap](../lean/MirrorPeriods/Walk/Gap.lean)과 [Shape](../lean/MirrorPeriods/Walk/Shape.lean)는 극점 네 개를 **전체**에서 고른다. 선형변환이 층이나 좌표축을 보존한다는 가정은 없다. |
| 논리적 결론 | [Family](../lean/MirrorPeriods/Walk/Family.lean)의 두 정리 `large_family`와 `not_question_6_10`은 임의의 자연수와 $n=1$을 각각 쓴다. 지지집합이 격자를 생성한다는 것은 대칭 보행의 기약성을 뜻한다. |
| 적용 한계 | 원문의 귀환확률을 상수항으로 바꾸는 식 (45)와 그 뒤의 설명을 따른다. 마르코프 연쇄의 확률공간은 따로 형식화하지 않았다. 가역 아핀변환, 정지확률 추가, 동일한 면 구조에 대한 원고의 귀결은 지면상 증명이다. |

평면에서 가로 변수 하나에만 인수 반사를 적용하면 윗변의 구간 길이는 불변이고 아랫변은 반대만큼 평행이동한다. 이 두 다각형은 전단변환으로 일치한다. 기존 기록의 평면 네 쌍 문제를 이 방법으로 해결했다고 해석할 수 없다.

## 확인 기록

Lean 4.35.0으로 당시 47개 모듈의 공개 정리 선언 620개를 추출했다. 자동 생성된 선언이 포함되어 있다. 빈 환경에서 기본 커널 재생, leanchecker-paranoid, nanoda_bin이 모두 통과했다. 공리는 propext, Classical.choice, Quot.sound만 사용했다. [검사 기록](https://github.com/nogongpal-pixel/Mathematical-Research/blob/9fcf4e07abf28548aa621ea962ac95730e16b3f1/problems/mirror-periods/lean/audit/status.txt)의 압축 전 내보내기 SHA-256은 `d932d614003000df17f07793ed06043dd4100714090e3f2147cb0fec68ac6b14`이다. 형식 명제와 원문 정의의 대응 및 학술적 우선권은 별도 검토 사항이다.
