# Hsu–Yao의 추측 1.5와 1.6

**Model ID:** GPT-6 (exact ID unavailable)

[원문 4쪽](https://arxiv.org/pdf/2607.28507v2#page=4) · [명제와 가정](TARGET.md) · [무공리 검증](lean/verification.txt) · [Mathlib 검증](adic/verification.txt) · [검토 기록](Review.md)

**1.6의 일반형에는 가약 표현을 이용한 반례가 있다. 1.5의 일반형은 이 연구에서 해결하지 못했다.** Lean은 1.6의 명시적인 적분 검사가 모든 지표에서 실패한다는 정리와 1.5의 일부 보조정리를 검증했다. 두 추측 전체를 처음부터 끝까지 형식화하는 작업은 남아 있다.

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

**미해결 범위**에는 일반 분할군의 이산 계열 표현에 대한 (J), 필요한 경우 (Q), 비분할군과 양의 표수에 대한 확장이 있다. 1.6의 반례는 1.5의 반례가 아니다.

## Lean 4.24.0 커널 검증

아래 두 검사는 모두 빈 환경에서 신뢰 수준 0으로 시작한다. 검증 대상과 허용 공리는 서로 다르다. 각 로그 끝에는 소스 파일의 SHA-256이 있다.

### 공리 0개인 부분

```bash
bash lean/verify.sh
```

[검증 로그](lean/verification.txt)에는 정리 18개와 그 의존성을 합친 선언 480개가 들어 있다. [검사기](lean/Replay.lean)는 공리를 하나라도 발견하면 중단한다.

* [Bounds](lean/Bounds.lean)는 쌍대 반군 생성과 지지집합의 정수 부등식을 다룬다.
* [Euler](lean/Euler.lean), [Shells](lean/Shells.lean), [Count](lean/Count.lean)는 스칼라 연산 법칙을 입력받아 모든 차수의 명시적인 이중 합에서 두 광선의 모순을 유도한다.
* [Locality](lean/Locality.lean)와 [Slice](lean/Slice.lean)는 피벗을 고정한 유한차분과 높이 하나를 남기는 연산을 다룬다.

### 표준 공리 3개를 사용하는 부분

Lean 4.24.0과 Git이 있는 환경에서 이 디렉터리를 기준으로 실행한다. Mathlib 복제본이 이미 있으면 해당 디렉터리를 스크립트에 넘기면 된다. 필요한 캐시가 모두 설치되어 있으면 `BKN_OFFLINE=1`로 캐시 다운로드를 생략할 수 있다.

```bash
git clone --depth 1 --branch v4.24.0 https://github.com/leanprover-community/mathlib4.git mathlib4
bash adic/verify.sh mathlib4
```

[검증 로그](adic/verification.txt)에는 정리 16개와 그 의존성을 합친 선언 34,526개가 있다. [검사기](adic/ReplayHaar.lean)가 허용하는 공리는 `propext`, `Classical.choice`, `Quot.sound`뿐이다.

* [Witness](adic/Witness.lean)의 `BKN.Five.witness`는 하나의 콤팩트 열린집합을 행렬 좌표 공간에 구성하고, 군의 모든 복소수 값 지표가 이 집합에 대한 명시적 적분 조건 `Passes`를 만족할 수 없음을 증명한다.
* [Box](adic/Box.lean), [Integral](adic/Integral.lean), [Haar](adic/Haar.lean)는 실제 $\mathbb Q_5$ 행렬과 가법 하르 적분을 연결한다. [Characters](adic/Characters.lean)는 지표가 중심 좌표를 통해 분해됨을 사용한다.
* [Laurent](adic/Laurent.lean)와 [Torus](adic/Torus.lean)는 수렴하는 급수, 원래 변수로의 치환, 여덟 인자의 곱, 음의 지수가 있는 로랑 다항식과의 비교를 다룬다.
* [Unitary](adic/Unitary.lean)의 `BKN.Locality.unitaryTail`은 각 좌표에서 로랑 다항식인 연속 함수열이 열린 조밀집합의 각 점에서 결국 0이면 전체 유니터리 토러스에서 공통 차수 이후 0임을 증명한다.

**형식화가 남은 연결 단계**는 모노이드의 정규화와 유한성, 유도 표현과 이와사와 적분 공식, 실제 국소인자의 식별, (S2)에서 `Passes`로 가는 함의, 1.5의 일반적인 해석·표현론 논증이다. 1.6에서 이 연결을 어떻게 쓰는지는 [반례 원고 마지막 절](CentralTwist.md#from-s2-to-the-machine-checked-test)에 있다. [검토 기록](Review.md)은 증명과 검사기의 범위를 구분한다.
