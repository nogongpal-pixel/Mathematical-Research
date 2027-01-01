# Hsu–Yao의 추측 1.5와 1.6

**Model ID:** GPT-6 (exact ID unavailable)

[논문 PDF](paper/central-twists.pdf) · [LaTeX 원고](paper/main.tex) · [논문 안내](paper/README.md) · [원문 4쪽](https://arxiv.org/pdf/2607.28507v2#page=4) · [명제와 가정](TARGET.md) · [무공리 검증](lean/verification.txt) · [Mathlib 검증](adic/verification.txt) · [검토 기록](Review.md)

**1.6의 일반형에는 가약 표현을 이용한 반례가 있다. 1.5의 일반형은 이 연구에서 해결하지 못했다.** Lean에서 1.6의 다섯 좌표 블록으로 만든 대수의 정규화를 증명하고, 그 위의 한 지시함수가 어떤 매끄러운 지표를 곱해도 보렐 부분군에 대한 적분 조건을 만족하지 않음을 검증했다. 1.5의 일부 보조정리도 검증했다. 두 추측 전체를 처음부터 끝까지 형식화하는 작업은 남아 있다.

## 논문 읽는 순서

영문 연구 초안 *Central twists and locality for Schwartz spaces on L-monoids*의 정리 1.1과 3절은 반례를 다룬다. 정리 4.1은 가중치 다면체의 꼭짓점에서 구면 변환의 분모를 계산한다. 따름정리 4.2의 판정법을 임의의 콤팩트 지지 함수에 적용하려면 국소성이 필요하다. 기약 최고 가중치의 경우에는 [별도 논증](HighestWeight.md)에서 국소성을 가정하지 않고 다른 조건으로 포함 관계를 보인다.

정리 5.3은 국소성의 조건부 환원이다. 6절에서 일반선형군과 몫군의 조건을 검토하고, 명제 6.4에서는 토러스 위 일반화 고유공간의 작용에 필요한 분모 중복도를 계산한다. 정리 7.1은 원논문 정리 6.8과 관련된 토러스 국소성의 직접 증명이다. 비분할 토러스도 포함한다. 8절은 수학적 증명과 Lean으로 검증한 범위를 구별한다. 부록 A의 명제 A.1은 비분기 주계열 블록에서 임의의 랭크를 갖는 리바이 부분군에 대한 국소 적분을 다룬다. 이 초안은 외부 동료 심사를 거치지 않았으며 arXiv에 제출하지 않았다.

## 1.6  중심 꼬임

[반례 원고](CentralTwist.md)는 HY §4.3의 슈워츠 공간과 통상적인 분할 토러스의 국소 인자를 사용한다. 원문의 1.6은 7.4에서 다시 등장한다.

체를 $F=\mathbb Q_5$, 군을 $G=\mathbb G_m\times\mathrm{SL}_2\times\mathrm{SL}_2$로 둔다. 쌍대군의 두 사영선형군에 각각 2차 및 4차 대칭거듭제곱을 취한 뒤 직합하고, 첫 번째 중심 좌표를 곱한다. 이 표현은 원문의 조건 (G)를 만족한다.

원소 $(z,A,B)$에서 $d=v_5(z)$이고 $5^i,5^j$가 각각 두 행렬 성분의 최대 절댓값일 때, $2i+j\le 2d$인 집합의 지시함수를 사용한다. 이 함수가 실제 모노이드의 콤팩트 열린집합에서 온다는 것을 원고에서 보인다.

꼬임의 균등화원에서의 값을 $a$라 하자. 비분기인 경우 두 극단 광선에서 제타 적분의 계수는 각각 $(5a)^d$와 $(25a)^d$이다. 조건 (S2)에 따라 역국소인자를 곱한 뒤에는 충분히 큰 차수의 계수가 사라져야 한다. 각 광선에서는 인자 하나만 작용하므로 다음 두 등식이 동시에 필요하다.

$$5a=1,\qquad 25a=1.$$

이는 불가능하다. 분기인 경우에는 적절한 토러스 표현으로 단위 부분을 상쇄하면 국소 인자가 1이 되어 첫 번째 광선만으로도 모순이다. 따라서 이 함수에는 어떤 매끄러운 지표를 곱해도 (S2)가 성립하지 않는다. **기약 표현만으로 제한한 문제는 이 반례의 범위 밖이다.**

## 1.5  국소성

추측은 모든 국소 상수 함수 $h$에 대해 $f\in\mathcal S_\rho$이면 $hf\in\mathcal S_\rho$라고 말한다. 아래 결과는 각 원고에 명시한 외부 정리를 전제로 한다.

| 원고 | 적용 범위 |
| --- | --- |
| [CharacterCuts](CharacterCuts.md) | 모노이드에 정칙으로 연장되는 군 지표의 이산 값매김으로 자르는 경우. 단위 지표와의 호환성을 추가하면 해당 지표를 통해 얻은 국소 상수 승수도 다룬다. |
| [RankOne](RankOne.md) | $\mathrm{GL}_2$의 홀수 대칭거듭제곱 및 $\mathrm{SL}_2\times\mathbb G_m$의 짝수 대칭거듭제곱과 명시된 직합. |
| [Product](Product.md) | 두 반단순 인자가 중심 좌표 하나를 공유하고 표현이 인자별 직합으로 분해되는 경우의 환원. 1.6의 반례 자료도 포함된다. |
| [Spherical](Spherical.md) | 분할군에서 함수와 승수가 모두 같은 초특수 극대 콤팩트 부분군에 대해 좌우 불변인 경우. |
| [Reduction](Reduction.md) | 표수 0 분할군에서 유한한 종류의 행렬 계수 검사로의 환원. 모든 정밀도와 모든 콤팩트 부분군 수준에 대한 검사는 여전히 필요하다. |

**이번에 추가한 논증**은 행렬의 한 원소를 자르는 경우에도 유도 표현의 계수를 비교할 수 있는 방법을 제시한다. 특히 [GL₃ 원고](GL3.md)는 $\rho=\operatorname{Sym}^4(\mathrm{std})\otimes\det^{-1}$에서 $A=(\det g)g$의 $A_{11}$을 임의의 정밀도로 자르는 문제를 다룬다. 아래의 결과는 모두 원고에서 명시한 가정 아래의 수학적 논증이다.

| 원고 | 증명한 단계와 가정 |
| --- | --- |
| [GL₃](GL3.md)와 [대칭거듭제곱](SymmetricPowers.md) | $\mathbb Q_p$의 유한 확장 위에서 $\mathrm{GL}_n$의 $\operatorname{Sym}^{nk+1}\otimes\det^{-k}$를 임의의 콤팩트 부분군 수준에서 다룬다. 정규화된 상수항, 라돈 역변환과 그 지지집합에 관한 결과 등을 쓴다. |
| [자케 모듈](Jacquet.md) | 군의 경계에 대응하는 리바이 부분군에서 역국소인자가 원래 인자를 나누는 충분조건 (J)를 제시한다. 일반선형군에서는 분절 분류와 바일–들리뉴 매개변수로 확인한다. |
| [점근 비교](Asymptotics.md) | 표수 0 분할군에서 경계의 면에 따라 $\dim\rho$를 줄이는 귀납 논증이다. 모든 관련 포물선 부분군에 대한 점근 비교와 지지집합 정리, (J), 필요한 경우 몫군에 대한 조건 (Q)를 전제로 한다. |
| [A형](TypeA.md) | 일반선형군 매개변수의 사영을 사용하는 분할 A형 군에서 (J)와 (Q)를 확인한다. 점근 비교 원고의 나머지 가정은 유지된다. |

[몫군 논증](Quotient.md)은 유한 중심 피복과 직곱에 대한 반단순 매개변수의 호환성 아래 (Q)를 증명한다. [G₂의 첫 계산](G2.md)과 [정칙 꼭짓점의 계산](G2regular.md)은 (J)의 강한 형태가 실패하는 이유를 보여 준다. 특히 후자의 경우에는 실제로 선택한 면에 조르당 블록이 남지만, 명시한 반단순 매개변수 가정 아래 국소인자가 이중극을 상쇄한다.

| 추가 논증 | 적용 범위 |
| --- | --- |
| [스프링거 섬유](Springer.md) | 이와호리 고정 벡터가 있는 검사의 보렐 경계에서 최고 가중치 선다발의 외대수로 분모를 제어한다. 기하학적 표준 모듈 및 매개변수의 식별을 가정한다. |
| [반단순 랭크가 1인 리바이 부분군](HeckeRankOne.md) | 해당 이와호리 블록의 헤케 대수에서 스타인버그 표현에 대한 검사를 사용한다. |
| [여러 A₁ 인자의 결합](Coupled.md) | 서로 독립된 여러 A₁ 인자에 동시에 작용하는 표현으로 위 계산을 확장한다. |
| [논문 6절](paper/main.tex) | 고차 리바이 부분군에서 멱영 작용의 상을 기록하는 그래프의 폐포를 이용해 분모를 제거하는 충분조건을 증명한다. |
| [슈타인베르크 다양체에서의 계산](Lifting.md) | 비분기 주계열 블록에서는 반단순 원소를 고정하기 전에 각 멱영 궤도에서 작용의 상을 기록하는 그래프를 만들고, 남은 항의 지지집합을 줄여 가며 국소 적분의 분모를 제거한다. 원고에 명시한 기하학적 표준 모듈과 국소 인자의 호환성이 필요하다. |

리바이 부분군에서 잘라 낸 함수가 이미 해당 슈워츠 공간에 들어간다는 전제 아래의 계산이다. 귀납 단계 도중에 분기된 표현에 대한 검사가 필요할 수 있으므로 이 결과만으로 국소성이 따라오지는 않는다. 부록 A.6은 같은 블록에서 정의 표현에 유계 바일 작용을 허용한다.

**미해결 범위**에는 일반군에서 각 층의 분자를 하나의 전역식으로 합치는 문제, 다른 베른슈타인 블록, 비분할군과 양의 표수의 일반적인 경우가 있다. G₂ 계산과 1.6의 반례 어느 쪽에서도 1.5의 반례가 나오지 않는다.

## Lean 4.24.0 커널 검증

아래 두 검사는 모두 빈 환경에서 신뢰 수준 0으로 시작한다. 검증 대상과 허용 공리는 서로 다르다. 각 로그 끝에는 소스 파일의 SHA-256이 있다.

### 공리 0개인 부분

```bash
bash lean/verify.sh
```

[검증 로그](lean/verification.txt)에는 정리 20개와 그 의존성을 합친 선언 570개가 들어 있다. [검사기](lean/Replay.lean)는 공리를 하나라도 발견하면 중단한다.

* [Bounds](lean/Bounds.lean)는 쌍대 반군 생성과 지지집합의 정수 부등식을 다룬다.
* [Euler](lean/Euler.lean), [Shells](lean/Shells.lean), [Count](lean/Count.lean)는 스칼라 연산 법칙을 입력받아 모든 차수의 명시적인 이중 합에서 두 광선의 모순을 유도한다.
* [Locality](lean/Locality.lean)와 [Slice](lean/Slice.lean)는 피벗을 고정한 유한차분과 높이 하나를 남기는 연산을 다룬다.
* [Jet](lean/Jet.lean)의 `BKN.Jet.Extraction.clear`는 계수 대수에서 분모를 곱해 유한합을 얻은 뒤 스칼라 선형함수로 계수를 추출해도 공통 분모가 충분함을 증명한다. 대수 연산의 법칙과 다항식의 계수별 나눗셈 관계를 입력으로 받는다.
* [Strata](lean/Strata.lean)의 `BKN.Strata.Data.assemble`은 각 층에서의 계수 검출, 열린 층에서의 유한합의 연장, 경계에서의 나눗셈 관계 등을 가정하고 전체 유한합을 구성하는 귀납법을 검증한다. 이 가정을 실제 기하학적 대상에서 확인하는 논증은 부록 A에 있다.

### 표준 공리 3개를 사용하는 부분

Lean 4.24.0과 Git이 있는 환경에서 이 디렉터리를 기준으로 실행한다. Mathlib 복제본이 이미 있으면 해당 디렉터리를 스크립트에 넘기면 된다. 필요한 캐시가 모두 설치되어 있으면 `BKN_OFFLINE=1`로 캐시 다운로드를 생략할 수 있다.

```bash
git clone --depth 1 --branch v4.24.0 https://github.com/leanprover-community/mathlib4.git mathlib4
bash adic/verify.sh mathlib4
```

[검증 로그](adic/verification.txt)에는 정리 78개와 그 의존성을 합친 선언 40,055개가 있다. [검사기](adic/ReplayHaar.lean)가 허용하는 공리는 `propext`, `Classical.choice`, `Quot.sound`뿐이다.

**최종 정리**는 [Symmetric.lean](adic/Symmetric.lean)의 `BKN.Five.HY.counterexample`이다. 다섯 블록의 좌표환과 쌍대 원뿔로부터 만든 좌표환의 일치, 분수체와 정규화, 군의 열린 매장, 모든 꼬임에 대한 포함 관계의 실패를 하나의 정리로 검증한다. [Counterexample.lean](adic/Counterexample.lean)의 `single_counterexample`은 모든 꼬임에 공통으로 쓰이는 한 지시함수를 지정한다.

1. [NormalModel](adic/NormalModel.lean)은 군의 정칙함수 중 투영한 좌표 대수 위에서 정수적인 함수들을 모두 추가하고 모든 다항식 관계를 부과한다. [FiniteModel](adic/FiniteModel.lean)의 근의 크기 상계를 써서 지시함수의 콤팩트 지지를 증명한다.
2. [GroupHaar](adic/GroupHaar.lean)와 [Canonical](adic/Canonical.lean)은 콤팩트 부분군의 부피가 1인 하르 측도를 구성한다. [Decomposition](adic/Decomposition.lean), [Rect](adic/Rect.lean), [Cosets](adic/Cosets.lean), [Iwasawa](adic/Iwasawa.lean)는 잉여류의 분해와 부피 계산으로 이와사와 적분 공식을 증명한다.
3. [Induced](adic/Induced.lean)는 정규화된 유도 표현과 그 쌍대의 공변성 및 국소 상수 조건을 검증한다. [Tate](adic/Tate.lean)는 중심의 단위 지표를 상쇄하는 유니터리 자료를 구성하고 여덟 개의 테이트 인자를 계산한다.
4. [ScalarTest](adic/ScalarTest.lean)는 중심 매개변수를 바꾼 뒤 군 위의 적분에서 곱공간의 절대수렴을 얻는다. [GroupTest](adic/GroupTest.lean)와 [CircleTest](adic/CircleTest.lean)는 이 조건을 두 광선의 계수 모순으로 환원한다.
5. [Unitary](adic/Unitary.lean)의 `BKN.Locality.unitaryTail`은 각 좌표에서 로랑 다항식인 연속 함수열이 열린 조밀집합의 각 점에서 결국 0이면 전체 유니터리 토러스에서 공통 차수 이후 0임을 증명한다.
6. [AlgebraPoints](adic/AlgebraPoints.lean), [Domain](adic/Domain.lean), [Charts](adic/Charts.lean), [Normalization](adic/Normalization.lean)은 대수 준동형으로 나타낸 점의 위상과 군의 열린 매장, 정역성, 네 좌표 차트에서의 정수적 닫힘, 분수체에서의 정규화를 검증한다. [DualCone](adic/DualCone.lean)은 두 가중치 목록에서 좌표환을 복원한다.
7. [Weights](adic/Weights.lean)는 이변수 동차다항식 위의 대각 작용과 고정공간에서의 행렬식을 계산한다. [CompactPicture](adic/CompactPicture.lean), [Cone](adic/Cone.lean), [Spectral](adic/Spectral.lean)은 보렐 부분군의 유도 표현, 양의 원뿔 조건 (C2), 군 대수의 정칙함수에서 [MinimalLevi](adic/MinimalLevi.lean)의 필요조건을 얻는다.

**남은 형식화**에는 원논문의 일반적인 쌍대군과 국소 대응을 이 분할 토러스의 작용 및 국소 인자와 식별하는 단계, 원문의 기약 표현을 이용한 모노이드 구성이 이 다섯 블록으로 주어진다는 비교, 1.5의 기하학과 표현론 논증이 있다. 구체적인 좌표환의 정규화 자체는 Lean으로 증명했다. [논문 8절](paper/main.tex)과 [검토 기록](Review.md)에 상세 범위를 표시했다.
