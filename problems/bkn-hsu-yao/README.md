# Hsu–Yao의 추측 1.5와 1.6

**Model ID:** GPT-6 (exact ID unavailable)

[논문 PDF](paper/central-twists.pdf) · [LaTeX 원고](paper/main.tex) · [논문 안내](paper/README.md) · [원문 4쪽](https://arxiv.org/pdf/2607.28507v2#page=4) · [명제와 가정](TARGET.md) · [무공리 검증](lean/verification.txt) · [Mathlib 검증](adic/verification.txt) · [검토 기록](Review.md) · [1.6 단독 커널 검사](Cubic.md)

**1.5에 대해서는 초첨점 지지와 반단순 프로베니우스 자료의 호환성 (I) 아래 필요충분조건을 얻었다. 1.6에는 바일 작용이 자명한 가약 표현과 바일 작용이 비자명한 기약 L-표현을 이용한 두 반례가 있다.** [정리 1.2](paper/central-twists.pdf#page=2)와 [정리 O.1](paper/central-twists.pdf#page=109)은 반단순 매개변수가 초첨점 지지, 직곱, 중심 등원사상과 호환되면 상대 랭크와 체의 표수에 관계없이 국소성이 성립한다는 서면 증명이다. 원문의 짧은 공리 목록과 이 호환성 조건은 구별해야 한다.

Lean에서 1.6의 다섯 최고 가중치 표현으로 만든 행렬 모노이드의 정규성과 가역원군을 증명했다. 한 지시함수가 어떤 군 지표를 곱해도 필요한 조건을 만족하지 않음을 검증했다. 보렐 검사에 다른 분광 검사를 임의로 더해도 같은 결론이 성립한다. 1.5는 [논문 8.11절](paper/central-twists.pdf#page=29)에 명시한 입력 아래 모든 면의 인자 일치와 국소성이 동치임을 Lean에서 검증했다. 1.6의 토러스 반례는 별도로 구체적인 모노이드와 전체 행렬계수 검사를 써서 증명했다. 1.5의 일반적인 형식화에는 미완성 부분이 있다.

### 1.6의 2차원 반례

**[GradedLine](adic/GradedLine.lean)의 `BKN.Five.Local.Standard.negative`가 이 경우의 보편적 존재 명제를 부정한다.** 국소성이 성립하고 바일 상이 유한한 기약표현만으로 한정해도 성립하지 않는다. 이 정리만 새 커널에서 검사하면 [의존 선언 59,394개](adic/negative.txt)가 나온다. 표준 공리 세 개를 쓰고 추가 공리는 없다. [재현 방법과 증명 순서](Cubic.md) 및 [논문 부록 T](paper/central-twists.pdf#page=127)에서 구체적인 정의를 확인할 수 있다.

[정리 Q.1](paper/central-twists.pdf#page=119)에서는 $F=\mathbb Q_5$와 $T=\mathbb G_m$을 쓴다. $X^3-5$의 세 근을 순열로 움직이는 바일군의 작용에서 좌표 합이 0인 평면을 취한다. 그 작용을 $\sigma$라 하면 $\rho(z,w)=z\sigma(w)$는 기약 L-표현이다. 연결 쌍대군에 제한하면 같은 가중치가 두 번 나타난다. 모노이드는 아핀 직선이다.

모든 1차원 지표는 관성군 안의 특정 3순환 교환자를 1로 보낸다. 이 교환자는 평면에 0 이외의 고정벡터를 남기지 않으므로 모든 역국소인자는 1이다. 한편 $\mathbb Z_5$의 지시함수에 지표 $\theta$를 곱하면 적당한 단위적 검사에서 $1/(1-\theta(5)X)$가 남는다. 어떤 지표로도 포함 관계를 만들 수 없다.

[정리 Q.2](paper/central-twists.pdf#page=120)는 비분할 토러스를 포함하여 꼬임의 정확한 조건을 제시한다. 바일군이 가중치 기저를 순열로 움직이는 경우에는 꼬지 않은 포함이 성립한다. HY 6.2절 보조정리 6.4의 궤도별 테이트 인자 공식에는 가중치의 중복도 공간에 대한 추가 정보가 필요하다. 이 지적은 바일 작용이 자명한 첫 번째 반례와 독립이다.

[논문 8.12절](paper/central-twists.pdf#page=30)의 Lean 검증은 프로베니우스 원소의 구성, 세 근의 순열 작용, 기약성, 관성군 고정공간, 실제 곱셈 하르 적분을 포함한다. 바일군은 5와 서로소인 차수의 단위근에 대한 작용으로 정의했다. 일반적인 국소 유체론을 구성하지 않고 모든 바일 지표를 한꺼번에 다룬다.

### 같은 공간에서 확인한 두 추측의 결론

[정리 S.1](paper/central-twists.pdf#page=125)의 일차원 판정에서 $\omega$는 단위군 문자를 균등화원에서 1이 되게 연장한 것이고 $D_\omega$는 해당 역국소인자이다. 매끄러운 꼬임 $\theta$가 모든 시험함수에 대해 통하려면 다음 조건이 필요충분하다.

$$D_{(\theta|_{\mathcal O^\times})^{-1}}\big(\theta(\varpi)^{-1}\big)=0.$$

역국소인자 하나라도 비상수이면 가능한 꼬임이 있다. 가능한 꼬임이 유일하려면 비상수인 역국소인자를 갖는 문자가 하나이고 그 다항식의 서로 다른 근도 하나여야 한다. [명제 S.3](paper/central-twists.pdf#page=127)에서 근의 중복도는 콤팩트 지지 함수로 나눈 공간의 조르당 블록 크기로 나타난다.

[따름정리 S.2](paper/central-twists.pdf#page=126)에서 위 삼차 확장으로 만든 공간은 정확히 $C_c^\infty(\mathbb Q_5^\times)$이다. 1.5는 성립하고 1.6은 실패한다. 매끄러운 꼬임에 대해서는 시험함수의 원점에서의 값이 0인지가 그 함수의 포함 여부를 결정한다.

Lean은 $\mathbb Q_5$에서 실제 하르 적분과 모든 단위적 문자, 모든 스칼라 행렬계수, 복소수 변수의 Laurent 다항식 조건, 단위군 평행이동이 생성하는 공간의 유한 차원성, 로그 높이의 모든 차수에 대한 감소 조건을 사용한다. [LineFamilies](adic/LineFamilies.lean)와 [FullCubic](adic/FullCubic.lean)에서 정리 S.1의 국소성, 주어진 꼬임의 판정, 꼬임 존재 조건 및 따름정리 S.2를 검증했다. 서로 다른 꼬임의 수와 명제 S.3은 서면 증명이다.

## 1.5를 이해하기 위한 핵심 결과

주어진 함수의 지지집합이 모노이드의 경계에 닿을 수 있다. 경계에서 국소상수 함수를 곱한 뒤에도 원래 역국소인자 하나로 모든 제타 적분의 극을 소거할 수 있는지가 문제다.

* [부록 N](paper/central-twists.pdf#page=98)에서는 완비화한 베른슈타인 대수를 자케 지수의 크기에 따라 여과한다. 보조정리 N.5와 N.6은 완만한 유도 표현과 그 비분기 꼬임의 모든 도함수로 각각의 층을 검출한다. N.8은 허용된 극을 가진 연산자를 리바이 중심 작용을 거치는 유한합으로 나타낸다. 실수 지수의 내적을 최소화한 뒤 가중치 수준을 양쪽에서 차례로 검사하면, 일반화 고유공간에 남는 비분해 확장까지 포함해 정리 N.1을 얻는다. 기하학적 블록 모형이나 안정자 크기의 제한은 사용하지 않는다.
* [부록 O](paper/central-twists.pdf#page=109)는 비분할군과 양의 표수에서도 쓰이는 열린집합의 좌표를 증명한다. 모든 면에 대한 조건 (E)는 서로 같은 활성 인자를 갖는 두 유니터리 시험의 역국소인자가 일치한다는 뜻이다. (I)와 명시된 분광 가정 아래 국소성이 성립할 필요충분조건이 바로 이 조건이다. 역방향은 상수항의 높이 0에 모든 극이 나타나는 입력을 구성한다.
* [따름정리 O.4](paper/central-twists.pdf#page=114)는 양의 표수에서 Li–Huerta의 대응, 표수 0에서 일반선형군의 내부형들의 곱에 대한 통상적인 대응을 다룬다. 일반적인 표수 0 군에서는 사용 중인 완만한 매개변수가 필요한 반단순 호환성을 갖는다는 입력이 남는다. 이 논문은 일반 국소 랭글랜즈 대응을 구성하지 않는다.
* [부록 P](paper/central-twists.pdf#page=114)는 표수 0의 적용 사례를 넓힌다. [따름정리 P.2](paper/central-twists.pdf#page=116)는 중심단순대수의 축소노름 1인 군, 특수유니터리군, 이차공간의 특수직교군, GSp₄ 내부형의 유도군에서 출발한다. 이들의 스칼라 제한과 직곱을 취한 뒤 중심으로 나눈 군을 유도군으로 갖는 경우까지 다룬다. [따름정리 P.5](paper/central-twists.pdf#page=118)는 여기에 분할 심플렉틱군, 심플렉틱 유사군과 분할 G₂를 곱하는 경우를 정해진 대응으로 다룬다. 군의 여러 인자에 걸쳐 있는 가중치도 허용한다.
* [정리 R.1](paper/central-twists.pdf#page=123)은 각 입력의 층들이 유한 차원 공간을 생성할 때 각 극에서 중복도가 작은 검사만으로 보존 여부를 판정한다. [명제 R.3](paper/central-twists.pdf#page=124)은 매개변수 배정을 인위적으로 바꾸면 초첨점 지지 조건이 자명한 군에서도 국소성이 실패할 수 있음을 보인다. 통상적인 직곱 대응을 쓰면 같은 군에서 국소성이 성립한다.
* 1.5의 실제 군에 대한 조화해석, 표현론, 대수기하학의 입력은 서면 증명에 의존한다. Lean 재검사의 정리명과 실제 가정은 [검토 기록](Review.md)을 참조한다. 이 연구는 외부 심사를 거치지 않았다.

### Lean에서 확인한 국소성 판정의 범위

[EuclideanCriterion.lean](adic/EuclideanCriterion.lean)의 `BKN.ComplexShell.Tests.criterion`은 군에서 모노이드로 가는 사상, 측도, 등급 함수 및 행렬계수를 입력받는다. 함수의 첫 번째 등급부터 각 등급의 적분을 복소수 형식적 멱급수로 만들고, 역국소인자를 곱한 결과가 다항식인지 검사한다. 국소상수 함수에 의한 곱셈은 모노이드 위에서 정의한다. `Ambient`와 `Passage`의 가정이 주어지면 이 공간의 국소성과 모든 면에서의 다항식 일치가 동치다.

구의 부호 영역마다 극솟값을 잡고 더 작은 방향을 찾는 기하학, 높이 0에서의 극의 중복도, 콤팩트 지지에서 공통 항등원 근방을 얻는 과정은 Lean 증명에 포함된다. 실제 리바이 부분군들의 유도 자료, 상수항의 이중 등급 항등식, 자케 모듈의 여과와 연산자 비교, 적분의 해석적 조건은 여전히 서면 증명을 사용한다.

## 논문 읽는 순서

영문 연구 초안 *Central twists and locality for Schwartz spaces on L-monoids*의 정리 1.1과 3절은 반례를 다룬다. 정리 4.1은 가중치 다면체의 꼭짓점에서 구면 변환의 분모를 계산한다. 따름정리 4.2의 판정법을 임의의 콤팩트 지지 함수에 적용하려면 국소성이 필요하다. 기약 최고 가중치의 경우에는 [별도 논증](HighestWeight.md)에서 국소성을 가정하지 않고 다른 조건으로 포함 관계를 보인다.

정리 5.3은 국소성의 조건부 환원이다. 정리 5.5와 5.6은 시험 표현과 분모를 고정하여 유도 표현의 검사를 그 유도에 쓰인 리바이 부분군의 이산계열 검사로 줄인다. 명제 5.7은 초첨점 지지의 상대 여차원이 1 이하인 경우를 다룬다. 6절에서 일반선형군과 몫군의 조건을 검토하고, 명제 6.4에서는 토러스 위 일반화 고유공간의 작용에 필요한 분모 중복도를 계산한다. 정리 7.1은 원논문 정리 6.8과 관련된 토러스 국소성의 직접 증명이다. 비분할 토러스도 포함한다. 8절은 수학적 증명과 Lean으로 검증한 범위를 구별한다. 부록 A의 명제 A.1은 비분기 주계열 블록에서 임의의 랭크를 갖는 리바이 부분군에 대한 국소 적분을 다룬다. 부록 B는 분기된 주계열 블록으로 논증을 확장한다. 부록 C에서는 매개변수 배정을 바꿨을 때의 실패를 다룬다. 이 초안은 외부 동료 심사를 거치지 않았으며 arXiv에 제출하지 않았다.

## 1.6  중심 꼬임

[반례 원고](CentralTwist.md)는 HY §4.3의 슈워츠 공간과 통상적인 분할 토러스의 국소 인자를 사용한다. 원문의 1.6은 7.4에서 다시 등장한다.

체를 $F=\mathbb Q_5$, 군을 $G=\mathbb G_m\times\mathrm{SL}_2\times\mathrm{SL}_2$로 둔다. 쌍대군의 두 사영선형군에 각각 2차 및 4차 대칭거듭제곱을 취한 뒤 직합하고, 첫 번째 중심 좌표를 곱한다. 이 표현은 원문의 조건 (G)를 만족한다.

원소 $(z,A,B)$에서 $d=v_5(z)$이고 $5^i,5^j$가 각각 두 행렬 성분의 최대 절댓값일 때, $2i+j\le 2d$인 집합의 지시함수를 사용한다. 이 함수가 실제 모노이드의 콤팩트 열린집합에서 온다는 것을 원고에서 보인다.

지시함수는 항등원 근방에서 1이다. 따라서 꼬인 함수가 국소상수이면 꼬임 지표도 매끄러워야 한다. 꼬임의 균등화원에서의 값을 $a$라 하자. 비분기인 경우 두 극단 광선에서 제타 적분의 계수는 각각 $(5a)^d$와 $(25a)^d$이다. 조건 (S2)에 따라 역국소인자를 곱한 뒤에는 충분히 큰 차수의 계수가 사라져야 한다. 각 광선에서는 인자 하나만 작용하므로 다음 두 등식이 동시에 필요하다.

$$5a=1,\qquad 25a=1.$$

이는 불가능하다. 분기인 경우에는 적절한 토러스 표현으로 단위 부분을 상쇄하면 국소 인자가 1이 되어 첫 번째 광선만으로도 모순이다. 따라서 이 함수에는 어떤 매끄러운 지표를 곱해도 (S2)가 성립하지 않는다. 이 반례의 바일 작용은 자명하다. 비자명한 바일 작용을 허용한 기약 L-표현은 위의 정리 Q.1에서 따로 다룬다.

## 1.5  국소성

추측은 모든 국소 상수 함수 $h$에 대해 $f\in\mathcal S_\rho$이면 $hf\in\mathcal S_\rho$라고 말한다. 아래 결과는 각 원고에 명시한 외부 정리를 전제로 한다.

| 원고 | 적용 범위 |
| --- | --- |
| [CharacterCuts](CharacterCuts.md) | 모노이드에 정칙으로 연장되는 군 지표의 이산 값매김으로 자르는 경우. 단위 지표와의 호환성을 추가하면 해당 지표를 통해 얻은 국소 상수 승수도 다룬다. |
| [RankOne](RankOne.md) | $\mathrm{GL}_2$의 홀수 대칭거듭제곱 및 $\mathrm{SL}_2\times\mathbb G_m$의 짝수 대칭거듭제곱과 명시된 직합. |
| [Product](Product.md) | 두 반단순 인자가 중심 좌표 하나를 공유하고 표현이 인자별 직합으로 분해되는 경우의 환원. 1.6의 반례 자료도 포함된다. |
| [Spherical](Spherical.md) | 분할군에서 함수와 승수가 모두 같은 초특수 극대 콤팩트 부분군에 대해 좌우 불변인 경우. |
| [Reduction](Reduction.md) | 표수 0 분할군에서 유한한 종류의 행렬 계수 검사로의 환원. 모든 정밀도와 모든 콤팩트 부분군 수준에 대한 검사는 여전히 필요하다. |

**행렬 좌표를 이용한 논증**은 행렬의 한 원소를 자르는 경우에도 유도 표현의 계수를 비교할 수 있는 방법을 제시한다. 특히 [GL₃ 원고](GL3.md)는 $\rho=\operatorname{Sym}^4(\mathrm{std})\otimes\det^{-1}$에서 $A=(\det g)g$의 $A_{11}$을 임의의 정밀도로 자르는 문제를 다룬다. 아래의 결과는 모두 원고에서 명시한 가정 아래의 수학적 논증이다.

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

### 시험 표현을 고정하는 방법

5절의 식 (5.7)은 원래 시험 표현 $\pi$의 정규화된 자케 모듈 $r_{P_b}\pi$에 속하는 모든 매끄러운 계수에 대해, 승수를 넣기 전의 적분이 원래의 분모 $D_\chi$로 정리되는지 묻는다. 면을 연속해서 자를 때는 충분히 큰 $N$에 대해 $Nb+b'$로 두 조건을 동시에 기록한다. 자케 모듈의 추이성을 쓰면 같은 시험과 분모를 유지할 수 있다. 각 단계에서 전체 슈워츠 공간에 속하는 입력 함수와 잔여 몫에 대한 조건 (Q)가 필요하다.

| 보충 원고 | 다루는 문제 |
| --- | --- |
| [유도 표현에서 이산계열로](Induction.md) | 일반 위치에서 실제 초첨점 지지로 여과를 분리한다. 특이점에서의 연장, 일치하는 지지에서의 중복도 상계, 특정 $G_2$ 이산계열의 모든 면을 다룬다. |
| [이산계열 비교](Discrete.md) | 극대 진리바이 부분군에 지지를 갖는 경우와 정칙 토러스 지지의 경우에 대한 직접 계산이다. |
| [주계열과 잔여 몫](Principal.md) | 일부 출력 시험에 대해서만 (Q)를 확인하는 방법 및 중심 지표와 감마 인자의 역할을 다룬다. |
| [상대근과 유리점](Relative.md) | 비분할군의 경계 좌표와 고정된 시험에 대한 환원을 다룬다. 8절은 양의 표수에서 필요한 기하학적 변경과 추가 입력을 명시한다. |

### 7차 원고에서 추가한 결과

| 원고 | 증명한 범위 | 필요한 입력 또는 한계 |
| --- | --- | --- |
| [부록 D, 46쪽](paper/central-twists.pdf#page=46) | 정리 D.1은 멱영 궤도 위 핵의 그래프를 이용해 분모를 한 궤도씩 제거한다. | 따름정리 D.4로 실제 표현에 적용하려면 §D.5의 세 가지 비교가 필요하다. 모든 블록에서 이 비교를 증명하지는 못했다. |
| [부록 E와 보충 원고](Bernstein.md) | 베른슈타인 중심의 점화식으로 원래 국소체 위에서 (A)의 깊은 영역 일치와 지지집합 경계를 보인다. 상대 랭크에 제한이 없다. | 호환되는 카르탕 분해, 베른슈타인 중심 정리, 완만한 표현을 통한 플랑슈렐 단사성을 쓴다. |
| [부록 F와 보충 원고](CorankTwo.md) | 분할군에서 초첨점 지지의 상대 여차원이 2인 경우를 다룬다. 길이 2의 비분해 확장에서 생기는 추가 극을 1차 미분으로 계산한다. | 무한소 바일 매개변수와 초첨점 지지의 호환성을 쓴다. |
| [부록 G와 보충 원고](Classical.md) | 분할 심플렉틱군과 홀수 차원 특수직교군에 등급 토러스를 붙인 경우에 여차원이 임의로 큰 예를 다룬다. | 아토베의 자케 모듈 공식, 매개변수 배정, 성분군 부호 조건 (C) 또는 (C′)을 사용한다. |

### 8차 원고에서 추가한 결과

[부록 H, 74쪽](paper/central-twists.pdf#page=74)의 정리 H.1은 (S)의 해석적 부분을 증명한다. 중심 값을 고정한 조각마다 구면 적분으로 임의의 지수 가중치에 대한 절대수렴을 얻는다. 정규화된 상수항의 지지는 플랑슈렐 단사성으로 제어한다. 부록 E의 점근 공식으로 이 경계를 군 전체에 옮기면 모노이드에서 지지의 폐포가 콤팩트하다. 따름정리 H.2는 각 등급 조각의 지지가 콤팩트하고 등급에 하한이 있을 때 일반 위치 유니터리 매개변수에 대한 다항식 검사로 충분함을 보인다. 국소 인자의 명시한 성질과 표준 조화해석 결과를 사용한다. 이 부분은 서면 증명이다.

[부록 I, 78쪽](paper/central-twists.pdf#page=78)의 정리 I.1은 모든 표수에서 잔여 몫에 대한 국소성 (Q)을 다룬다. 중심 등원사상으로 당겼을 때 첫 인자의 이산계열이 같으면 역국소인자가 같다는 조건 (E)로부터 (Q)를 얻는다. 무한소 바일 매개변수의 고유값에 관한 조건 (I)와 완만성을 추가하면 역도 성립한다. 증명에는 각 콤팩트 열린 부분군 수준에서 해당하는 모든 유니터리 시험의 극을 한꺼번에 실현하는 함수가 쓰인다. (E) 자체는 별도의 호환성 조건이다.

**분할군의 반단순 랭크가 3 이하인 경우**에는 [따름정리 M.5, 97쪽](paper/central-twists.pdf#page=97)을 볼 수 있다. 분할군의 반단순 랭크가 2 이하이면 명제 5.7과 정리 F.1로 모든 이산계열 검사를 다룬다. 이때 주계열에 대한 별도의 기하학적 가정은 필요 없다. 랭크 3에서 남는 여차원 3의 토러스 지지는 극 차수 공식과 근계의 개수로 정리 K.5 또는 M.3에 귀착한다. 이로써 따름정리 F.3에 쓰던 기하학적 표준 모듈 비교를 덜어 냈다. (Q), 관련 리바이 부분군에서의 무한소 매개변수 호환성과 부록 M의 표현론적 입력은 필요하다. (S)의 해석적 부분은 부록 H에서 다룬다. 더 높은 랭크에서는 다음 판정법을 적용할 수 있다.

| 새 결과 | 증명한 내용 | 가정 및 한계 |
| --- | --- | --- |
| [부록 J, 83쪽](paper/central-twists.pdf#page=83) | 최소값 논증으로 임의의 여차원에서 모노드로미를 원하는 포물 부분군에 놓는다. 따름정리 J.2는 자케 모듈의 모든 기약 구성인자에서 식 (5.7)을 준다. 정리 J.3은 정칙 지지에서 실제 모듈을 다룬다. | 각 관련 리바이 부분군에서 무한소 바일 매개변수가 초첨점 지지와 호환되어야 한다. 상대근의 경우에는 J.2절의 가정을 쓴다. |
| [부록 K, 87쪽](paper/central-twists.pdf#page=87) | 명제 K.3은 초첨점 안정자가 면의 리바이 부분군 안에 들어가면 해당 지지 성분이 기약임을 증명한다. 정리 K.5는 랭크 1 플랑슈렐 인자에 영점이 없을 때 모든 자케 모듈의 반단순성을 보인다. 안정자가 있어도 된다. | 랭크 1 얽힘 연산자의 성질과 하이어만의 극 차수 상계를 사용한다. |
| [부록 L, 89쪽](paper/central-twists.pdf#page=89) | 면의 리바이 부분군 안에서 지지가 정칙이면, 벽으로 나뉜 영역을 이용해 부분모듈의 분모를 검사한다. 중간 자케 모듈은 분해되지 않아도 된다. | 해당 초첨점으로 한 번 더 자케 제한한 성분들의 반단순성 및 극을 갖는 벽의 법선들의 독립성이 필요하다. |
| [부록 M, 92쪽](paper/central-twists.pdf#page=92) | 안정자가 반사 하나로 생성될 때 비분해 확장이 나타나는 영역을 제한한다. 서로 다른 비교 공간의 대각합을 하나의 공통 핵으로 옮겨 1차 미분에서 생길 수 있는 추가 극을 없앤다. | 정리 M.1의 부호 계산에는 쌍대군 가정이 필요 없다. 정리 M.3의 최종 비교에는 괄호 사상의 전사성 (M.1) 또는 명시한 궤도 교차 조건을 쓴다. 전사성은 분할 토러스 지지에서는 자동이다. |

부록 J–M의 개별 비교는 각 기약 구성인자와 일부 확장을 분석한다. 각각의 분모 나눗셈만으로는 비분해 확장에서 극의 차수가 높아지는 현상을 배제할 수 없다. 부록 N에서는 별도로 완비화한 대수에서 전체 연산자를 다루어 이 문제를 해결한다.

**가정의 한계**도 별개로 확인했다. 부록 C는 (LLC5)를 바일 작용이 자명한 대수적 표현에 한정한 조건 목록을 다룬다. 중심 지표와 매끄러운 꼬임, 주어진 표현의 (LLC7)까지 보존하면서 전군의 초첨점 매개변수만 교환하면 국소성이 깨진다. 이 배정은 통상적인 직곱 호환성을 어기므로 **통상적인 대응에 대한 1.5의 반례로 쓰지 않는다**.

## Lean 4.24.0 커널 검증

[RankThree](lean/RankThree.lean)의 `BKN.RankThree.residual`은 랭크 3의 일곱 근계 유형 및 세 단순근의 값이 각각 0, 1/2, 1 중 하나라는 조건 아래 극과 영점의 수를 계산한다. 영점이 있는 이산계열의 후보는 두 가지다. 근 목록의 식별과 반정수 범위로의 환원은 원고에서 증명한다.

아래 두 검사는 모두 빈 환경에서 신뢰 수준 0으로 시작한다. 검증 대상과 허용 공리는 서로 다르다. 각 로그 끝에는 소스 파일의 SHA-256이 있다.

### 공리 0개인 부분

```bash
bash lean/verify.sh
```

[검증 로그](lean/verification.txt)에는 정리 78개와 그 의존성을 합친 선언 1,538개가 들어 있다. [검사기](lean/Replay.lean)는 공리를 하나라도 발견하면 중단한다.

* [FaceCriterion](lean/FaceCriterion.lean)의 **`BKN.Faces.Datum.criterion`**은 승수를 곱한 모든 등급 계수의 조건과 각 면에서의 역국소인자 일치가 동치임을 증명한다. 높이 0에서의 상수항과 계수 전개, 잔여 몫에서의 보간, 경계 좌표와 분광 분해를 각각 `Detection`, `Interpolation`, `Rows.Expansion`에서 입력으로 받는다. 입력의 실제 구성은 서면 증명이다.
* [Separated](lean/Separated.lean)와 [LayerTest](lean/LayerTest.lean)는 완비화한 모듈에서 분모를 소거하는 데 필요한 단사성과 두 단계의 계수 검출을 다룬다. [ExponentTower](lean/ExponentTower.lean)는 지수별로 분모를 소거한 다음 올림의 합을 구성한다. [WeightPass](lean/WeightPass.lean)는 낮은 가중치와 높은 가중치에서 각각 시작하는 귀납 및 랭크 귀납을 결합한다.
* [LocalFactors](lean/LocalFactors.lean)와 [Multiplicities](lean/Multiplicities.lean)는 유리 급수의 정칙성, 유한 지지, 소거에 필요한 모든 인자의 중복도를 검증한다. [StringRatio](lean/StringRatio.lean)는 감마 인자의 공통 부분을 소거하고, [FaceSpan](lean/FaceSpan.lean)은 계수의 유한합과 이동을 허용하는 면별 귀납을 수행한다. [Semisimple](lean/Semisimple.lean)은 고유값의 중복도를 복원해 인자 일치와 연결한다.
* [KernelGraph](lean/KernelGraph.lean)는 다항식의 나눗셈, 유한 개 계수의 동시 올림, 닫힌 지지에 대한 귀납을 결합한다. 기하학적 사상의 전사성과 검출 성질 등은 입력이다.
* [Recurrence](lean/Recurrence.lean)는 충분히 큰 지수에서의 점화식으로 해를 연장하고 유일성과 지지 범위를 검증한다. 중심 원소의 구성과 한 단계 지지 추정은 원고에서 증명한다.
* [Planes](lean/Planes.lean)는 다섯 예외형의 양근 목록을 반사와 높이 하강으로 검사한 뒤 부록 F의 표를 검증한다. 독립적인 [Python 계산](verify_planes.py)은 단순근에서 직접 모든 근을 생성한다.
* [Anchored](lean/Anchored.lean)는 두 면을 합성하는 부등식과 공통 분모를 유지하는 귀납을 검증한다. 경계 조각으로 분해할 수 있다는 성질과 승수 없는 적분의 분모 조건은 입력이다.
* [Strings](lean/Strings.lean)는 프로베니우스 고유값 열의 시작점과 끝점을 세어, 반단순 중복도가 일치하고 면에 대응하는 열의 중심이 최소일 때 필요한 중복도 부등식을 증명한다.
* [Inertia](lean/Inertia.lean)는 부록 C의 두 관성군 지수 목록과 상수 계수 급수의 상쇄 여부를 검증한다. 매개변수의 배정은 수학적 논증으로 남는다.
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

[검증 로그](adic/verification.txt)에는 정리 363개와 그 의존성을 합친 선언 64,895개가 있다. [검사기](adic/ReplayHaar.lean)가 허용하는 공리는 `propext`, `Classical.choice`, `Quot.sound`뿐이다.

**정규화에 관한 정리**는 [Symmetric.lean](adic/Symmetric.lean)의 `BKN.Five.HY.counterexample`이다. 다섯 블록의 좌표환과 쌍대 원뿔로부터 만든 좌표환의 일치, 분수체와 정규화, 군의 열린 매장, 모든 꼬임에 대한 포함 관계의 실패를 하나의 정리로 검증한다. [Counterexample.lean](adic/Counterexample.lean)의 `single_counterexample`은 모든 꼬임에 공통으로 쓰이는 한 지시함수를 지정한다.

1. [NormalModel](adic/NormalModel.lean)은 군의 정칙함수 중 투영한 좌표 대수 위에서 정수적인 함수들을 모두 추가하고 모든 다항식 관계를 부과한다. [FiniteModel](adic/FiniteModel.lean)의 근의 크기 상계를 써서 지시함수의 콤팩트 지지를 증명한다.
2. [GroupHaar](adic/GroupHaar.lean)와 [Canonical](adic/Canonical.lean)은 콤팩트 부분군의 부피가 1인 하르 측도를 구성한다. [Decomposition](adic/Decomposition.lean), [Rect](adic/Rect.lean), [Cosets](adic/Cosets.lean), [Iwasawa](adic/Iwasawa.lean)는 잉여류의 분해와 부피 계산으로 이와사와 적분 공식을 증명한다.
3. [Induced](adic/Induced.lean)는 정규화된 유도 표현과 그 쌍대의 공변성 및 국소 상수 조건을 검증한다. [Tate](adic/Tate.lean)는 중심의 단위 지표를 상쇄하는 유니터리 자료를 구성하고 여덟 개의 테이트 인자를 계산한다.
4. [ScalarTest](adic/ScalarTest.lean)는 중심 매개변수를 바꾼 뒤 군 위의 적분에서 곱공간의 절대수렴을 얻는다. [GroupTest](adic/GroupTest.lean)와 [CircleTest](adic/CircleTest.lean)는 이 조건을 두 광선의 계수 모순으로 환원한다.
5. [Unitary](adic/Unitary.lean)의 `BKN.Locality.unitaryTail`은 각 좌표에서 로랑 다항식인 연속 함수열이 열린 조밀집합의 각 점에서 결국 0이면 전체 유니터리 토러스에서 공통 차수 이후 0임을 증명한다.
6. [AlgebraPoints](adic/AlgebraPoints.lean), [Domain](adic/Domain.lean), [Charts](adic/Charts.lean), [Normalization](adic/Normalization.lean)은 대수 준동형으로 나타낸 점의 위상과 군의 열린 매장, 정역성, 네 좌표 차트에서의 정수적 닫힘, 분수체에서의 정규화를 검증한다. [DualCone](adic/DualCone.lean)은 두 가중치 목록에서 좌표환을 복원한다.
7. [Weights](adic/Weights.lean)는 이변수 동차다항식 위의 대각 작용과 고정공간에서의 행렬식을 계산한다. [CompactPicture](adic/CompactPicture.lean), [Cone](adic/Cone.lean), [Spectral](adic/Spectral.lean)은 보렐 부분군의 유도 표현, 양의 원뿔 조건 (C2), 군 대수의 정칙함수에서 [MinimalLevi](adic/MinimalLevi.lean)의 필요조건을 얻는다.
8. [Standard](adic/Standard.lean)와 [Curves](adic/Curves.lean)는 두 행렬의 행렬식 관계로 단항식을 정리하고, 두 수축 속도를 동시에 변화시켜 다섯 블록의 대수가 이미 정규임을 증명한다. [Affine](adic/Affine.lean)의 **`BKN.Five.Standard.affine_counterexample`**은 중복을 허용한 89개 좌표의 다항식 영점집합 위에서 열린 매장, 지시함수의 국소 상수성과 콤팩트 지지, 모든 매끄러운 꼬임에 대한 보렐 검사 실패를 함께 증명한다.
9. [Highest](adic/Highest.lean)는 표수 0인 체에서 다섯 표현의 기약성과 최고 가중치, 정수 원뿔의 생성 조건을 검증한다. [Matrices](adic/Matrices.lean)는 중복 좌표를 제거해 61개의 실제 행렬 성분으로 좌표환과 위상을 복원한다. [Closure](adic/Closure.lean)는 가환 $\mathbb Q_5$-대수 위에서 행렬 곱에 대한 닫힘과 가역원군을 검증한다. **`BKN.Five.Highest.matrix_counterexample`**은 이 행렬 폐포의 유리점에서 같은 지시함수로 모든 꼬임을 배제한다.
10. [Projective](adic/Projective.lean)는 행렬식의 역거듭제곱을 곱한 대칭거듭제곱이 $\mathrm{GL}_2$의 중심을 통해 자명하게 작용함을 증명하고 $\mathrm{PGL}_2$의 표현을 구성한다. 두 인자의 직합으로 얻은 표현이 8차원이며 중심 등급이 1임을 검증한다. [Artin](adic/Artin.lean)의 **`BKN.Five.Artin.obstruction`**은 단위군 고정공간에 제한한 프로베니우스의 행렬식을 써서 같은 반례를 증명한다.
11. [Reflection](adic/Reflection.lean)과 [Strict](adic/Strict.lean)의 **`BKN.Reflection.signs`**는 유한 차원에서 벽을 하나까지 없앤 뒤의 엄격한 쌍대 부등식과 벽 개수 상한으로부터 반사 쌍의 부호가 같음을 도출한다.
12. [TwoFaces](adic/TwoFaces.lean)는 공통 핵에서 대각합의 합이 0임을 증명한다. [FirstOrder](adic/FirstOrder.lean)와 [JetDet](adic/JetDet.lean)의 **`BKN.FirstOrder.det_bound`**는 쌍대수 위 행렬식의 1차항을 직접 계산하여, 비교 사상들과 각 방향의 소거 항등식이 주어지면 원래 다항식이 미분항도 소거함을 검증한다.
13. [RootData](adic/RootData.lean)와 [Pinning](adic/Pinning.lean)은 두 정수 격자와 단순근을 구성한다. 두 행렬군의 토러스 매장과 상삼각 근 부분군에 대한 켤레작용에서 지수 2와 1을 각각 확인한다.
14. [WeightCone](adic/WeightCone.lean)과 [Weyl](adic/Weyl.lean)의 **`BKN.Five.Split.data_701`**은 8차원 표현의 실제 고유벡터에서 가중치를 얻고, 다섯 최고 가중치의 바일군 궤도가 실수 쌍대 원뿔과 그 안의 정수점 모노이드를 모두 생성함을 증명한다.
15. [Weil](adic/Weil.lean)은 관성군과 기하적 프로베니우스의 상이 주어졌을 때 고정공간 위 행렬식이 단위군 계산과 같음을 증명한다. 원소마다 모든 토러스 지표로 검사하면 매개변수의 값이 유일하게 결정된다.
16. [AllRows](adic/AllRows.lean)의 **`BKN.Five.Spectral.simultaneous`**는 임의의 추가 분광 검사와 높이 함수, 모든 군 지표에 대해 같은 지시함수가 실패함을 증명한다. **`BKN.Five.Spectral.no_inclusion`**은 원논문처럼 꼬임을 슈워츠 공간 쪽에 놓은 포함 관계를 부정한다. 쌍대군과 근 자료의 비교는 [논문 8.8절](paper/central-twists.pdf#page=27), 분광 조건의 정확한 범위는 [8.9절](paper/central-twists.pdf#page=28)에 있다.

17. [LocalFrobenius](adic/LocalFrobenius.lean), [CubicWeil](adic/CubicWeil.lean), [StandardCubic](adic/StandardCubic.lean), [RankOneTest](adic/RankOneTest.lean)의 정리 `BKN.Five.Local.Standard.disc_fails`는 모든 바일 지표 배정과 모든 꼬임에 대해 지정한 지시함수가 실패함을 증명한다.
18. [PoleFilters](lean/PoleFilters.lean)는 공리를 쓰지 않는 일차 인자 계산이다. [RowCriterion](adic/RowCriterion.lean)의 `BKN.Poles.Rows.iff_tests`는 복소수 위의 정리 R.1이다.

19. [LaurentModes](adic/LaurentModes.lean), [UnitQuotient](adic/UnitQuotient.lean), [LineShell](adic/LineShell.lean)은 양방향 급수의 계수를 복원하고, 유한 푸리에 역변환으로 지지집합을 제어한다. [LineRegular](adic/LineRegular.lean), [LineSpace](adic/LineSpace.lean), [LineGrowth](adic/LineGrowth.lean)은 콤팩트 지지 함수의 포함, 국소성, 충분히 큰 꼬임에서의 급감소를 증명한다.
20. [LineDisc](adic/LineDisc.lean), [LineFamilies](adic/LineFamilies.lean)의 `full_locality`, `full_twist`, `full_exists`는 모든 행렬계수로 검사한 결과이다. [FullCubic](adic/FullCubic.lean)의 `BKN.Five.Local.Standard.verdict`는 삼차 확장에서 나온 하나의 공간에 대해 두 결론을 묶는다.

21. [LineArtin](adic/LineArtin.lean)과 [LineCriterion](adic/LineCriterion.lean)은 행렬식의 근을 바일군 고유벡터와 연결한다. [WeilDegree](adic/WeilDegree.lean)와 [LineReciprocity](adic/LineReciprocity.lean)는 단위근에 대한 작용으로 명시적인 사상을 구성하고 그 부호와 꼬임 공식을 증명한다.
22. [LineSchur](adic/LineSchur.lean)는 처음에 차원을 제한하지 않은 허용 기약 등거리 작용을 단위적 문자로 환원한다. [LineCone](adic/LineCone.lean), [LineSpectral](adic/LineSpectral.lean), [LineRepresentations](adic/LineRepresentations.lean)는 모든 벡터와 쌍대벡터에 대한 양의 원뿔 조건을 검증한다.
23. [AffineLine](adic/AffineLine.lean)은 좌표 대수의 정규성, 유리점의 위상, 곱셈과 가역원을 다룬다. [GradedLine](adic/GradedLine.lean)의 `BKN.Five.Local.Graded.criterion`은 꼬임에 해당하는 1차원 부분표현이 있는지로 포함 관계를 판정한다.

**남은 형식화**에는 일반 대수군과 이 행렬군의 식별, 원문의 스킴 구성과 이 구체적인 정규 모노이드의 식별, 국소 유체론의 상호법칙 자체, 1.5의 기하학과 표현론 논증이 있다. 보렐 이외의 검사들은 임의의 추가 자료로 양화했다. 모든 군에 대한 국소 랭글랜즈 대응이나 유리형 연속 이론 전체는 형식화하지 않았다. [검토 기록](Review.md)에 세부 사항을 표시했다.
