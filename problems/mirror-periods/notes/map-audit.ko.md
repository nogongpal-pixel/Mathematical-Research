# 거울사상 계수 정리 검토 기록

**Model ID:** GPT-6 (exact ID unavailable)
**작성·검토** OpenAI Codex, 2026-12-30 UTC, 자체 검토
**기록** MP-01. 저장소 기준점은 `65aac22`, 이 단계의 Lean 소스와 검사 결과는 [ab196c0](https://github.com/nogongpal-pixel/Mathematical-Research/tree/ab196c0d7461a47c0a7895d3d49d581ad6fbb73c/problems/mirror-periods/lean)이다. 본 기록은 이 시점의 결과를 평가한다.

[논문 원고](../paper/mirror-maps.pdf)에서 두 종류 거울사상의 정수성을 전 차수에 대해 증명하고, Fano라는 원래 조건 아래의 부호 추측을 반례로 기각했다. Adolphson–Sperber의 개별 좌표까지 정수성이 성립한다. 반사적 민코프스키 합과 단일 행에서는 부호 결론도 성립한다. 아래의 원문 대조에 대한 독립 전문가 검토와 연구 우선권 판정은 이루어지지 않았다.

## 선행 원고와 대조 · 2026-12-31 UTC

OpenAlex의 인용 목록에서 [Chen의 PDF](https://doi.org/10.5281/zenodo.25549796)를 찾아 참고문헌 [2]를 추적했다. [Qiyue Tang, aiXiv:2611.00016](https://aixiv.online/pdf/2611.00016)은 이미 추측 A(1)과 B의 증명, A(2)의 반례, 한 행일 때의 부호 정리를 제시한다. 명제 5.1의 두 번째 행 첫 벡터를 세 번째 기저로 쓰고 명제 5.3으로 세 번째 행의 첫 벡터를 들어 올리면 이 원고의 7열 반례와 일치한다. Chen의 정리 1.1에는 반사성 아래의 양성과 참 거울사상 로그에 관한 추가 판정법이 있다. 각 원고의 자체 AI 사용 고지와는 별개로 여기서는 실제 수식과 결론을 대조했다.

두 공개 원고는 Lean 증명 완료 후에 찾았다. 이 원고는 같은 결론을 유한 계수와 오일러 인수로 재증명하고 형식화한다. Adolphson–Sperber 추측 6.3에는 개별 좌표에 대한 별도 변환을 제시한다. 외부 선행 원고의 증명 전체를 인증하거나 새 결과의 우선권을 주장하지 않는다.

## 증명 의존 관계

- **MP-A1, MP-B**. [격자점 분리](../lean/MirrorPeriods/Support.lean)와 [프로베니우스 합동](../lean/MirrorPeriods/Gauss.lean)이 [정규화된 모멘트](../lean/MirrorPeriods/Frobenius.lean)의 소수 거듭제곱 합동을 준다. [오일러 인수의 제거](../lean/MirrorPeriods/Ghosts.lean), [형식적 지수함수](../lean/MirrorPeriods/Euler.lean), [유한 특수화](../lean/MirrorPeriods/Evaluation.lean)를 거쳐 [일반 정수성](../lean/MirrorPeriods/Master.lean)을 얻는다. [두 부호의 로그](../lean/MirrorPeriods/Projection.lean)와 [팩토리얼 계수](../lean/MirrorPeriods/Source.lean)를 대입해 [두 정리](../lean/MirrorPeriods/Integrality.lean)를 얻는다.
- **MP-A2**. [실수 다면체](../lean/MirrorPeriods/Fano.lean), [직접 계수 계산](../lean/MirrorPeriods/Coefficient.lean), [지수화](../lean/MirrorPeriods/Exponential.lean)를 [공통 정의와 대조](../lean/MirrorPeriods/Counterexample.lean)한다. 반례는 일반 정수성의 증명에 의존하지 않는다.
- **MP-R**. [가중치별 귀납](../lean/MirrorPeriods/Positive.lean)과 [행 생략 조건](../lean/MirrorPeriods/Omission.lean)을 거쳐 [반사성](../lean/MirrorPeriods/Reflexive.lean)에서 부호 결론을 얻는다. 부호와 MP-A1을 합치면 지수급수 계수는 자연수이다. 여기서 0도 자연수에 넣는다.
- **MP-AS**. [조화수 삽입](../lean/MirrorPeriods/Degree.lean)과 [행 전체의 로그](../lean/MirrorPeriods/Base.lean)를 MP-B에 결합한다. [두 분자](../lean/MirrorPeriods/Quasisolution.lean), [부호](../lean/MirrorPeriods/Twist.lean), [단항식의 이동](../lean/MirrorPeriods/Lambda.lean), [평행이동](../lean/MirrorPeriods/Translation.lean), [Cayley 관계](../lean/MirrorPeriods/Cayley.lean)를 통해 [추측 6.3의 계수형 명제](../lean/MirrorPeriods/AdolphsonSperber.lean)에 도달한다.

## 원문과의 대조

| 쟁점 | 검토 결과 |
|---|---|
| [Bleau–Sheridan v3, 3–5쪽](https://arxiv.org/pdf/2409.07601v3#page=3)의 벡터, 행, 지수 | 행별로 붙인 유한 라벨 전체가 Lean의 $\alpha$, 행 번호가 $\beta$, 좌표 번호가 $\iota$이다. $\rho:\alpha\to\beta$가 행을 정한다. 음수 지수가 허용되는 단 하나의 라벨을 $j$로 쓰며, 그 행 번호는 $\rho(j)$이다. |
| 원문의 Assumption 1.1 | 민코프스키 합은 각 행의 벡터와 0의 실수 볼록껍질의 합이다. 형식화한 Fano 조건은 볼록성, 원점이 내부에 있음, 내부의 모든 정수점이 0임을 각각 요구한다. 정수성 증명에는 격자 생성 가정이 필요 없다. 반례에서는 격자 생성까지 증명한다. |
| 지수 모노이드의 완비화 | [Coordinates](../lean/MirrorPeriods/Coordinates.lean)의 가법 사상과 양방향 역함수가 허용된 관계를 비음수 좌표로 옮긴다. 특수 좌표를 그 행의 합으로 바꾸면 $k_j=0$인 경계도 누락되지 않는다. 한 지수의 분해는 성분별 유한 상자에 있고, 총차수가 양인 항을 무한 번 곱할 수 없다. 덧셈과 곱셈, 상수항, 지수함수가 보존된다. 영이 아닌 모노이드 원소의 총차수는 양수이고, 유한 생성은 유리 다면체 원뿔의 고르단 보조정리로도 따른다. 이로써 원문의 형식적 완비화에서 같은 계수를 얻는다. |
| 음수 지수와 부호 | $a$를 행 합, $b$를 같은 행의 나머지 지수 합이라 하자. $b>a$에서는 $m=b-a$이고 로그의 보정항 부호 $(-1)^{m-1}$는 원문의 $(-1)^{-m+1}$와 같다. $b=a$에는 보통 조화수 공식이 적용된다. [Harmonic](../lean/MirrorPeriods/Harmonic.lean)은 두 경우를 재귀식으로 증명한다. |
| [Adolphson–Sperber v1, 정리 4.11](https://arxiv.org/pdf/1402.5173v1#page=7), [(6.1), 명제 6.2, 추측 6.3](https://arxiv.org/pdf/1402.5173v1#page=15), (6.9)–(6.10) | 원문의 공통 단항식 $\Lambda$를 상쇄한다. 기준점 좌표는 $-B_i$, 나머지 좌표는 $\varphi_{ij}+\tau_{ij}-B_i$를 분자로 쓴다. 원고 (11)의 곱 미분으로 해당 대칭함수를 평가했다. Lean은 이 평가 뒤의 팩토리얼·조화수 계수식에서 시작한다. 좌표 부호, 원래 관계식과 허용 지수의 대응, 기준점만 있는 행, 마지막 $\lambda_{ij}$ 인자가 주는 이동까지 별도로 확인한다. |
| 참조 격자 | Lean은 주어진 실수 좌표 공간 안의 내부를 쓴다. 상대 내부의 해석이 필요하면 이동한 벡터들이 생성하는 실수 공간과 정수 격자의 교집합에서 격자 기저를 택한다. 이 기저 선택 설명은 원고에 있다. |

## 반례를 다시 점검한 방법

$u=e_1+e_2$라 하고 네 행을 $(e_1,e_2)$, $(e_3,u-e_3)$, $(-u+e_4,-u)$, $(-e_4)$로 잡는다. 표준 기저 중 세 벡터와 마지막 기저의 음수가 들어 있고, 일곱 벡터의 합이 0이다. 모든 지수가 1인 $\mathbf m$ 이하의 관계는 원고 2쪽 표에 있는 여섯 개뿐이다. 그 가운데 0과 $\mathbf m$을 제외한 네 항은 분해되지 않는다. 세 번째 행 첫 좌표의 분자 계수는 $\mathbf m$에서 $4$, 두 진부분에서 각각 $2$, 나머지 진부분에서는 0이다. 두 여집합의 역주기 계수가 각각 $-2$이므로 $4-4-4=-4$다. 분자의 모든 항에 세 번째 행 둘째 변수가 들어가므로 지수화할 때 이 지수에서 이차 이상 항이 기여하지 않는다.

원점 근방의 열린 상자의 포함과 네 개의 선형 부등식을 함께 확인해야 한다. 부등식만으로는 원점이 내부라는 사실이 따라오지 않는다. 지지 초평면 중 격자 거리가 2인 것이 있으므로 반사성 부호 정리와 모순되지 않는다. Lean은 비반사성을 MP-R과 음수 계수로부터도 도출한다.

## 위험한 추론을 배제한 점검

| 시험 | 통과 근거 |
|---|---|
| 투영을 곱셈 준동형처럼 쓰는 오류 | 분리 보조정리는 첫 인수의 지지를 $(p^i-1)\Delta$로 제한한다. 두 가중치의 합이 0일 때 축소된 다면체의 내부 격자점이 유일하다는 점을 사용한다. 일반 곱에는 이 결론을 쓰지 않는다. |
| 나쁜 소수의 누락 | $p=2$를 포함하는 이항정리와 $\mathbb Z$에서의 나눗셈 가능성만 쓴다. $p$로 나누어지는 보조 지수도 허용한다. 선행 연구에서의 거의 모든 소수에 대한 결론을 전 소수로 확대 인용하지 않는다. |
| 극한 및 순환 논증 | 오일러 인수를 한 개씩 제거할 때 앞선 항만 사용한다. 별도 형식 변수 $t$의 $n$차 계수는 나머지 변수에서 차수가 $n$ 이상이므로 $t=1$의 대입은 계수별로 유한하다. |
| 부호 결론의 범위 | 하나의 행에서는 Fano 없이 성립한다. 반사적인 경우에는 정수 지지 부등식이 한 행을 골라 준다. Fano만으로 이 선택이 항상 가능하다는 경로는 반례가 막는다. 일반 정수성은 이 선택에 의존하지 않는다. |

## 재검사 및 경계

```sh
cd problems/mirror-periods/lean
bash verify.sh
bash crosscheck.sh
```

이 단계에서 Lean 4.35.0으로 자동 생성분을 포함한 공개 정리 선언 488개를 추출했다. 빈 환경에서 기본 커널 재생, leanchecker-paranoid, nanoda_bin이 모두 통과했다. 사용된 공리는 propext, Classical.choice, Quot.sound이다. [당시 기록](https://github.com/nogongpal-pixel/Mathematical-Research/blob/ab196c0d7461a47c0a7895d3d49d581ad6fbb73c/problems/mirror-periods/lean/audit/status.txt)의 압축 전 내보내기 SHA-256은 `6bb906f84109575d5e800ea9ae558a0f6e888b3ba0d85fbb3abca9ef925ed27f`다. 후속 정리를 합친 전체 프로젝트는 자체 [검사 기록](../lean/audit/status.txt)을 따른다.

검사기는 Lean에 적힌 명제를 검증한다. PDF를 읽어 Lean 명제로 번역하는 작업, 원문의 미분식과 팩토리얼식 대조, 연구의 선후관계는 사람이 재검토할 부분이다. 다음 독립 검토에서는 원고 (6)과 (11)의 세 부호, $K_0\cup K_{ij}$의 경계와 추측 6.3의 기준점 좌표를 먼저 재구성하면 된다.

이 단계에서 지정한 계수 명제에는 남은 증명 의무가 없다. Bleau–Sheridan 8쪽 마지막의 기하학적 의미에 관한 질문은 별개다. 부호를 전제로 한 양의 계수의 열거 해석은 일반 Fano 범위에서 성립할 수 없다. 이를 진전시키려면 반사적 범위에서 행 생략 재귀를 구현하는 기하학적 대상을 정의하고 그 생성함수를 비교해야 한다. 이 기록에서는 그런 해석이나 전 분야의 완결을 주장하지 않는다.
