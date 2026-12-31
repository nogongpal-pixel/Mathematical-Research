# 거울사상의 정준좌표와 하우스도르프 모멘트

**Model ID:** GPT-6 (exact ID unavailable)  
**기록** MP-03 · OpenAI Codex · 2026-12-30 UTC · 동일 모델 내 교차 검토  
[논문 초안](../paper/hausdorff.pdf) · [LaTeX](../paper/hausdorff.tex) · [검증된 Lean 소스와 로그](https://github.com/nogongpal-pixel/Mathematical-Research/tree/2305911f3578f5d050fa4247ad30876f710ffff9/problems/mirror-periods/lean)

## 결론

Krattenthaler–Rivoal [원문 7쪽](https://arxiv.org/pdf/1102.5375v1#page=7)의 **추측 1.9**를 증명했다. 같은 쪽의 수치 관찰도 성립한다. $N_j\ge2$인 모든 비어 있지 않은 유한 튜플, $k\ge0$과 $m\ge1$에 대해

$$
(-1)^{\max(0,k+1-m)}[z^m](C_{\mathbf N}z-1)^k q_{\mathbf N}(z)>0.
$$

즉 $m=1$에서 $m=k+1$까지 부호가 번갈아 나오며, 그 뒤로 양수가 유지된다. 상수항은 0이다. 예를 들어 $k=3$이면 1차부터 부호는 $-,+,-,+,+,+,\ldots$이다. 이 문헌은 $q_{\mathbf N}$을 정준좌표라 하고 그 합성 역함수 $z_{\mathbf N}$을 거울사상이라 한다. 여기서 계수 부호를 증명한 대상은 $q_{\mathbf N}$이다.

## 원문에서 형식 명제까지

1. [원문 2–3쪽](https://arxiv.org/pdf/1102.5375v1#page=2) 식 (1.1), (1.3), (1.4)는 각 $N_j$에 대해 기약잉여류를 모두 쓰고 중복을 보존한다. [Residues](../lean/MirrorPeriods/Moments/Residues.lean)에서 이 목록과 $C_{\mathbf N}$을 만들고 양의 스케일 및 여수 $a\mapsto1-a$에 대한 닫힘을 증명한다. 분모 $N_j$는 2 이상이므로 구간 $1\le r<N_j$가 정확하다. 원문의 $N_j=1$ 제거 관례를 적용했다.
2. [Specialize](../lean/MirrorPeriods/Moments/Specialize.lean)와 [Coordinates](../lean/MirrorPeriods/Moments/Coordinates.lean)의 $F_m,G_m$은 $C_{\mathbf N}^m$을 뺀 계수이다. [Scaling](../lean/MirrorPeriods/Moments/Scaling.lean)은 그 인자를 복원한 두 급수의 몫을 형식적으로 지수화한 뒤 $X$를 곱한다. `canonical_eq`는 이 연산과 변수 재조정의 순서를 바꿔도 같음을 말한다.
3. [Signs](../lean/MirrorPeriods/Moments/Signs.lean)의 `kr_signs`, `kr_conjecture_1_9`가 각각 전체 부호, 양수 범위에 대응한다. 자연수 뺄셈은 음수가 되면 0으로 처리된다. 유한 차수 계산에 대한 외삽이 들어가지 않는다.


## 검증한 논리적 연결

정규화된 $A=\exp(G/F)$의 $m$차 계수부터 시작한 $k$차 차분을 $D_{m,k}$라 쓰고, 차분은 현재 항에서 다음 항을 빼는 방향으로 정한다. $m\ge k+1$이면 원하는 계수는 $C_{\mathbf N}^{m-1}D_{m-1-k,k}$이다. 그 이전의 계수는 바로 전 행에서 이웃한 두 계수를 빼서 구한다.

| 단계 | 취약할 수 있는 점 | 검토 결과 |
|---|---|---|
| [유한 격자에서의 분해](../lean/MirrorPeriods/Moments/Spectral.lean) | 직교계가 전체 공간을 생성하는가 | 구간별 영점과 상수 벡터로 차원과 같은 개수의 직교 벡터를 만들고 [좌역행렬](../lean/MirrorPeriods/Moments/Dual.lean)을 확인했다. |
| [사영 계수의 상한](../lean/MirrorPeriods/Moments/Slope.lean) | 양수만으로는 지수화 후의 부호를 보존할 수 없다. | [한 번의 부호 변화](../lean/MirrorPeriods/Moments/Kernels.lean)로 양쪽 첫 모멘트를 각각 제어하여 상한 1을 얻었다. 끝에서 잘린 기하급수 꼬리의 방향도 포함된다. |
| [두 극한](../lean/MirrorPeriods/Moments/Truncation.lean) | 격자 간격과 절단 길이의 극한 순서 | $q$를 고정한 뒤 절단 길이를 무한히 늘리고 다음에 $q\uparrow1$로 보낸다. 균등 수렴은 가정하지 않는다. [지수형 미분 방정식](../lean/MirrorPeriods/Moments/Equation.lean)의 계수 귀납으로 극한을 식별한다. |
| [실제 매개변수](../lean/MirrorPeriods/Moments/Nonnegative.lean) | 여수쌍의 존재와 예외 | $u=1-\alpha(1-q), v=q/u$가 곱 조건을 정확히 만족한다. 나머지는 기울기 조건만 쓴다. [순열](../lean/MirrorPeriods/Moments/Symmetry.lean)로 실제 목록에 옮긴다. |
| [엄밀한 양수성](../lean/MirrorPeriods/Moments/Strict.lean) | 극한에서 0이 될 가능성 | [첫 두 계수](../lean/MirrorPeriods/Moments/Prepend.lean)에서 $D_{1,1}>0$을 증명하고 파스칼 항등식으로 모든 방향에 전파했다. 유일한 한 원소 목록 $[1/2]$은 [카탈랑 식](../lean/MirrorPeriods/Moments/Catalan.lean)을 급수 정의에서 도출한 뒤 [차분비](../lean/MirrorPeriods/Moments/Beta.lean)를 귀납으로 증명했다. |

소스 스냅샷 `2305911`에서 앞선 두 연구와 합해 97개 모듈, 자동 생성분 포함 공개 정리 선언 1,031개를 Lean 4.35.0에서 검사했다. 이 중 이번 연구가 추가한 것은 50개 모듈, 선언 411개이다. 표준 세 공리만 사용했고 내보낸 증명은 기본 커널, `leanchecker-paranoid`, `nanoda_bin`이 모두 받아들였다. 이 숫자는 독립된 난제의 수가 아니다.


## 해석적 확장과 검증의 경계

원고 §§5–7은 서브에이전트가 제안한 해석적 증명을 바탕으로 함께 점검한 부분이다. 모든 $a_i\in(0,1)$에 대해 $A_\tau=\exp(\tau G/F)$의 계수가 $[0,1]$ 위의 확률측도의 모멘트일 필요충분조건은 $0\le\tau\le1$이다. $0<\tau\le1$일 때 양 끝에 원자가 없고 내부 전체에서 연속인 양의 밀도를 갖는다. 따라서 양의 차분과 그 모든 한켈 소행렬식의 양수성을 얻는다. $zA_\tau$는 $\operatorname{Re}z<1$에서 단사이다. 이 확장과 적분 표현은 **수학적 증명 단계**이며 현재 Lean 검증 범위는 위의 이산적 증명이다.

- 베타변수 곱의 로그 밀도가 로그오목한 경우에는 같은 복소 적분값을 갖는 거듭제곱 밀도와 비교한다. 차이의 질량과 1차 모멘트가 모두 0이라는 조건에 엄밀히 볼록한 함수의 현을 적용한다.
- $B=\sum_i(1-a_i)<1$이면 원점에서 밀도가 발산한다. 이 경우 $(1-e^{-s})^{B-1}$를 먼저 분리하고 베타분포 계열에서 각도를 맞춘다. 경계에서는 밀도와 주값 적분을 동시에 맞춘다. $B=1$은 앞 경우에 포함된다.
- [Liu–Pego 판본 v4](https://arxiv.org/pdf/1401.8052v4#page=2) 정리 1(iii)에서 (i)와 따름정리 1이 주는 판정법을 사용한다. 실수 구간에서의 해석성, Pick 성질, 0에서의 값과 정규화를 각각 대조했다. 부록 정오표에서 다루는 역산식과 보조정리 3은 사용하지 않는다. 밀도는 푸아송 핵으로 직접 복원한다.
- 더 검토할 부분은 임의의 실수 매개변수에 대해 사용하는 보조정리 6.3의 경계 전개와 매개변수 미분, 따름정리 7.1의 경계 적분이다. 이들이 원래 추측의 Lean 증명에 필요한 가정은 아니다.

## 문헌 판정

[Krattenthaler–Rivoal 2012](https://doi.org/10.1017/S1446788712000122)의 명시적 추측에 대한 판정이다. [Roth–Ruscheweyh–Salinas](https://arxiv.org/abs/0802.2475v1) 정리 1.5–1.6의 변환 비, [Sugawa–Wang](https://arxiv.org/abs/2411.04345v1) 보조정리 2.3의 Pick 판정법과 [Dunkl](https://arxiv.org/abs/1304.6671v1) 정리 1의 베타변수 곱 밀도 전개는 인접 결과다. 정준좌표와 역함수를 구분하고 기하급수에 대한 가중 변환의 지수화까지 비교했다.

여섯 arXiv 검색식 `KRpick`, `KRanalytic`, `KRauthors`, `KRmoments`, `KRbeta`, `KRcoordinate`에서 버전 ID 중복을 제거한 282건의 제목과 초록을 선별했다. Crossref와 Semantic Scholar의 인용 정보도 보조적으로 확인했다. 이후 arXiv 밖의 자료까지 넓혀 2026-12-29 공개된 [S. Pineda Montoya의 원고](https://aixiv.online/abs/2612.12004)를 확인했다. 정리 A와 따름정리 2.9에 같은 부호 결론과 소행렬식의 양성이 있다. §§12–13은 거듭제곱 범위와 일반 매개변수까지 다룬다. 원고의 추측 1.10, 1.8, 1.9는 각각 Krattenthaler–Rivoal arXiv판의 1.9, 1.7, 1.8에 대응한다. 해당 원고의 식 (1.5)에서 $Q$는 여기서 쓰는 $Q_1$을 $C_{\mathbf N}$으로 나눈 값이다. 이 비교에 따라 이 연구의 주된 기여는 별개의 유한 격자 증명과 그 형식화로 분류했다. 외부 심사, 모든 언어와 매체의 선행 연구 포괄, 우선권 판정은 이루어지지 않았다.

| 확인한 원문 | PDF SHA-256 |
|---|---|
| 1102.5375v1 | `4f47dca71f77b990c29a3d293499d44f74e7846b5cfc179d418a812565fa499b` |
| 1401.8052v4 | `2b5bfab352fb64af3db1feaeeb89a4c80c2e93df3b0c0b4e84b9bf62eb584cb8` |

