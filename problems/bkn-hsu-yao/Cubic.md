# 1.6을 부정하는 단일 정리의 검증

**Model ID** GPT-6 (exact ID unavailable)

[Hsu–Yao v2, 4쪽](https://arxiv.org/pdf/2607.28507v2#page=4) · [반례의 수학적 증명](paper/central-twists.pdf#page=119) · [정의 비교](paper/central-twists.pdf#page=127) · [Lean 정리](adic/GradedLine.lean) · [단독 재검사](adic/negative.txt)

## 결론

$F=\mathbb Q_5$, $T=\mathbb G_m$, $\nu=\mathrm{id}$로 둔다. $X^3-5$의 세 근에 대한 바일군의 순열표현에서 좌표 합이 0인 복소 평면 $V$의 작용을 $\sigma$라 쓰자. $\rho(z,w)=z\sigma(w)$는 유한 바일 상을 갖는 2차원 기약 $L$-표현이다. 연결 쌍대군에 제한하면 가중치 1이 두 번 나타난다.

$$
 X_\rho(F)=\mathbb Q_5,\qquad
 \mathcal S_\rho(T(F))=C_c^\infty(\mathbb Q_5^\times).
$$

모든 군 지표 $\theta:\mathbb Q_5^\times\to\mathbb C^\times$에 대하여 $\theta\mathbf 1_{\mathbb Z_5}$는 원점을 뺀 군에서 콤팩트 지지를 갖지 않는다. 이 하나의 시험함수로 모든 후보를 동시에 배제한다. 꼬임을 슈워츠 공간 쪽에 놓는 원문의 관례에서는 $\theta$를 역지표로 바꾼다. 한편 이 공간은 모노이드 위의 모든 국소상수 함수의 곱셈에 닫혀 있다. 이 예에서 1.5는 참이다.

## 논증의 순서

1. [LocalFrobenius](adic/LocalFrobenius.lean)와 [CubicWeil](adic/CubicWeil.lean)이 $\mathbb Q_5$의 대수적 폐포에서 프로베니우스를 구성한다. 바일군의 상은 $S_3$이고 관성군에 속한 교환자 하나가 3순환으로 작용한다.
2. [StandardCubic](adic/StandardCubic.lean)의 평면에는 이 3순환이 고정하는 0 이외의 벡터가 없다. 모든 1차원 바일 지표는 교환자를 1로 보낸다. 따라서 어느 지표로 꼬아도 관성군 고정공간은 0이고 그 위의 역국소인자는 1이다.
3. [RankOneTest](adic/RankOneTest.lean)의 직접 검사는 가장 짧은 해석적 증명이다. 국소상수성이 성립한다고 가정하면 $\theta$는 매끄럽다. 단위군에서 $\theta$를 상쇄하는 문자로 적분하면 $(1-\theta(5)X) I(X)=1$이 된다. 역국소인자 1을 곱해도 $X=\theta(5)^{-1}$의 극이 남는다.
4. [LineRepresentations](adic/LineRepresentations.lean)와 [LineFamilies](adic/LineFamilies.lean)는 양의 원뿔 위에서의 절대수렴과 로랑 다항식 조건을 모든 벡터와 쌍대벡터로 검사한다. [LineSpace](adic/LineSpace.lean)와 [LineGrowth](adic/LineGrowth.lean)는 지지집합과 감소 조건을 다룬다. [AffineLine](adic/AffineLine.lean)은 가중치에서 만든 대수와 그 유리점들을 계산한다.
5. [GradedLine](adic/GradedLine.lean)에서 `BKN.Five.Local.Graded.criterion`은 이 가중치 조건 아래 주어진 꼬임이 통할 필요충분조건을 증명한다. $\theta$가 매끄러워야 하며, $\theta\circ c$가 $\sigma$의 부분표현이어야 한다. 여기서 $c$는 [LineReciprocity](adic/LineReciprocity.lean)의 명시적 사상이다. `BKN.Five.Local.Standard.cubic`은 2차원 예의 모든 결론을 묶는다. `BKN.Five.Local.Standard.negative`는 국소성을 만족하고 바일 상이 유한하며 국소상수인 기약표현으로 한정해도 보편적인 꼬임 존재 명제가 거짓임을 보인다.

## 해석 범위

* 바일군은 5와 서로소인 차수의 단위근에 대한 작용으로 정의했다. [WeilDegree](adic/WeilDegree.lean)는 그 작용의 산술적 차수 $d$와 5진 원분지표 $u$를 다룬다. 기하적 정규화에서 $c(w)=5^{-d(w)}u(w)$를 역상호사상으로 읽는 대목은 [Milne, I, Example 3.13 및 Corollary 4.12](https://www.jmilne.org/math/CourseNotes/CFT.pdf)의 국소 유체론을 사용한다. 반례의 행렬식 계산은 바일 지표를 어떤 방식으로 배정해도 성립한다.
* Lean에서 검증한 명제는 이 체와 이 토러스에 대한 구체적인 정의를 쓴다. 원문의 일반 환원군 용어가 이 정의들로 특수화된다는 비교는 논문 부록 S와 T에서 서술한다. 일반 환원군의 국소 랭글랜즈 대응을 형식화하지 않았다.
* Hsu–Yao 2.9절은 바일 상이 유계라는 조건을 쓴다. 6.2절의 가중치 기저가 순열로 움직인다는 추가 해석 아래에서는 이 2차원 예가 해당하지 않는다. 원문의 (LLC5)를 모든 순수 바일 표현에까지 적용하는 해석의 모순과, 여기서 선택한 자기쌍대 바일 표현에 대한 항등식은 논문 1절과 부록 Q에 설명했다. 논문 3절의 다른 반례는 바일 작용이 자명하다.

## 재현

Lean 4.24.0과 Mathlib 커밋 `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`을 준비하고 이 디렉터리에서 실행한다.

```sh
bash adic/verify-negative.sh /path/to/mathlib4
```

[스크립트](adic/verify-negative.sh)는 새 임시 디렉터리에서 필요한 모듈을 빌드한다. [커널 검사기](adic/ReplayHaar.lean)의 원본 환경을 `GradedLine` 하나로 지정한 뒤 `negative`와 그 의존 선언을 신뢰 수준 0의 빈 커널 환경에 넣어 검사한다. 이미 Mathlib 캐시가 있으면 `BKN_OFFLINE=1`을 지정할 수 있다. 출력의 핵심 두 줄은 다음과 같다.

```text
checked BKN.Five.Local.Standard.negative
PASS: 1 roots, 59394 declarations including dependencies, axioms [propext, Classical.choice, Quot.sound]
```

위 세 공리는 Lean 표준 공리다. 사용자 정의 공리나 미완성 증명은 없다. [공리 0개인 별도 재검사](lean/verification.txt)는 대수적 계산 등을 다루며 위 정리의 의존성 수에 더해서 세지 않는다.
