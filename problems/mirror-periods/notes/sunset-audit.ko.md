# 선셋 적분의 거울사상에서 수렴반경을 결정하는 점

**Model ID:** GPT-6 (exact ID unavailable)

2026-12-31 UTC · [영문 초고](../paper/sunset-radius.pdf) · [LaTeX](../paper/sunset-radius.tex) · [Lean](../lean/MirrorPeriods/Sunset) · [정수 구간 검산](../checks/sunset/README.md)

## 원문에서 조건으로 남긴 부등식

Maennel–Vanhove [arXiv:2610.10828v2 44쪽](https://arxiv.org/pdf/2610.10828v2#page=44)의 식 (11.5)는 정리 11.4에 붙은 충분조건이다. [비고 11.6](https://arxiv.org/pdf/2610.10828v2#page=46)은 $4\le n\le9$에서 조건을 수치로 확인했고, $n=4,5$에서 120차 안팎의 계수비가 시사한 특이점과 부호를 기록한다. 저자는 이 부등식에 별도 추측 번호를 붙이지 않았다.

원 위에서 독립적으로 균등하게 뽑은 단위 복소수 $w_j$에 대해

$$
q=|w_1+\cdots+w_n|^2,\qquad
Q(y)=y\exp\{-\mathbb E\log(1+yq)\},\qquad
\rho_n=\exp\{-\mathbb E\log(n^2-q)\}
$$

로 둔다. 여기서 $n$은 칼라비–야우 다양체의 차원이고 적분의 루프 수는 $n-1$이다. 역함수 $y(Q)$는 원점에서 $y=Q+O(Q^2)$인 가지다.

**원고의 정리 1.1.** 모든 정수 $n\ge4$와 $0\le u\le n^2$에 대해

$$
\mathbb E\log|q-u|-\mathbb E\log(n^2-q)
\le\log\left(1-\frac{2227}{65536}\left(1-\frac{u}{n^2}\right)\right).
$$

따라서 최댓값을 주는 점은 $u=n^2$ 하나다. 원문 정리 11.4에 대입하면 역함수의 테일러 수렴반경은 $\rho_n$이다. 추가로 원고 3절에서 수렴원 위의 유일한 특이점이 $-\rho_n$임을 밝히고, $\alpha=(n-1)/2$, $A=\mathbb E(1-q/n^2)^{-1}$로 써서 다음 계수 점근식을 얻는다.

$$
[Q^m]y(Q)\sim
\frac{(-1)^m n^{n/2}}{\rho_n^m n^2(4\pi)^\alpha A^{\alpha+1}m^{\alpha+1}}.
$$

**원고의 정리 1.2.** [원문 식 (6.8)–(6.9)](https://arxiv.org/pdf/2610.10828v2#page=28)의 대각선 후손 생성함수 $\mathcal D_a^\Delta$ 전체에도 같은 반경과 유일한 경계 특이점이 나타난다. $0\le a\le n-2$ 각각의 계수는 어느 차수 이후 0이 되지 않으며 부호가 교대한다. 처음 몇 차수부터 교대한다는 뜻은 아니다. 주항 상수 $D_1$은 양수이고 $r>1$에서 $D_r$가 항상 0이 아닌지는 열어 두었다.

## 증명의 핵심과 실패 가능성 점검

1. $X=q/n^2$로 놓는다. 단위벡터들의 평균은 하나씩 뺀 표본평균들의 평균이다. $z\mapsto|z|^{2m}$의 볼록성으로 $\mathbb E X^m$은 $n$에 대해 증가하지 않는다. 네 걸음일 때 두 쌍으로 나누어 얻는 이항계수 합에서 첫 여섯 항을 직접 계산하고 나머지 항은 망원합으로 누르면 $A\le128845/65536<2$이다.
2. $Y=(1-X)^{-1}$, $v=1-u/n^2$라 쓰면 $|q-u|/(n^2-q)=|1-vY|\le1-2v+vY$이다. 로그의 오목성과 첫 단계로 결론이 나온다. 영점에서는 로그의 정의가 문제가 될 수 있으므로 마지막 각도에서 이차식을 인수분해해 각 준위집합이 영측집합이고 로그가 적분 가능함을 먼저 보였다. 역수도 적분 가능하다.
3. 복소변수 $z=-n^2y$의 절단평면에서 단사성을 확인하고, 역함수의 정의역 경계가 도달할 수 있는 반지름을 첫 부등식으로 제한한다. $z=1$ 부근의 점프는 $-\log X$의 누적분포를 준다. 원 위의 각도를 하나 고정한 뒤 남은 $n-1$변수의 이차형식 행렬식은 $n^{-n}$이다. 이 값이 점근식 상수를 결정한다. 홀수 차원에서는 로그항이 생겨 감마함수 역수의 단순영점까지 반영해야 한다.
4. 후손의 경우 역함수의 특이항이 합성에서 사라질 수 있다. 베셀 적분으로 해석적 나머지를 분리하고 모든 비해석적 항이 사라진다는 가정을 모순으로 바꾼다. 홀수 차원에서는 로그와 변수의 거듭제곱을 같이 비교한다. 4의 배수 차원에서는 두 해석적 가지를 양의 실축을 따라 무한대까지 비교한다.
5. $n\equiv2\pmod4$인 경우에는 두 가지 사이의 부등호가 바뀐다. 이때 완전 상쇄를 가정하면 원고 식 (23)의 구간 어딘가에서 도함수가 0이어야 한다. $n\ge126$은 실근만 갖는 다항식의 로그미분으로, 나머지 30개 차원은 정수 구간으로 이를 배제했다. 1,890개 구간은 $u=n^2$에서의 주항 상수와는 다른 값을 검사한다.

## Lean이 검증한 경계

| 주장 | 검증 자료 |
|---|---|
| 원 위 균등표본, 푸리에 직교성, 네 걸음의 모멘트 | [Fourier](../lean/MirrorPeriods/Sunset/Fourier.lean) · [Haar](../lean/MirrorPeriods/Sunset/Haar.lean) |
| 이항계수 부등식, 망원합, 차원 비교, 역수 평균의 명시적 상계 | [Central](../lean/MirrorPeriods/Sunset/Central.lean) · [Comparison](../lean/MirrorPeriods/Sunset/Comparison.lean) |
| 각 준위의 영측도와 로그 적분 가능성 | [CircleLog](../lean/MirrorPeriods/Sunset/CircleLog.lean) · [TorusLog](../lean/MirrorPeriods/Sunset/TorusLog.lean) |
| 엄격한 부등식, 원문 (11.5), (11.3)의 하한값과 (11.6)의 일치 | [Potential](../lean/MirrorPeriods/Sunset/Potential.lean)의 `potential_estimate`, `potential_lt`, `condition_11_5`, `cutRadius_eq_rho` |

모든 기호의 이름 앞에는 `MirrorPeriods.Sunset.`이 붙는다. [검사 기록](https://github.com/nogongpal-pixel/Mathematical-Research/blob/108e5d9e4c786bbdd2b195c74d89ee4bbf6704a4/problems/mirror-periods/lean/audit/status.txt)에는 이 원고까지 포함해 자동 생성분을 포함한 공개 정리 선언 1,430개가 들어 있다. 빈 환경의 기본 Lean 커널과 두 추가 검사기에서 통과했다. 내보내기 파일의 압축 전 SHA-256은 `3a7dd87f6a31b36a56f3ebc22f9cb269319034e5c50153d7f3f851c9f07dc225`다.

절단선에서의 하한값과 실제 테일러 반경의 대응은 원문 정리 11.4 또는 원고 3절을 쓴다. 특이점 해석, 계수 점근식, 후손의 거울 정리, 부호 교대 및 7절의 정수 계산은 Lean 검증 밖이다. 기하학적 해석은 원문 정리 6.9를 사용했다. 독립 학술 심사는 받지 않았다.

## 문헌 대조

2026-12-30~31 UTC에 arXiv의 거울사상·해석학 관련 9개 검색식으로 모은 고유 판본 372건에서 거울사상 또는 거울좌표라는 말이 있는 110건, 수렴·특이점·부호 등으로 좁힌 59건을 검토 대상으로 분류했다. 원문과 아래 자료의 해당 본문을 대조했다. [OpenAlex의 원문 인용 항목](https://api.openalex.org/works?filter=cites:W7221153710) 다섯 건은 두 번째 행부터 여섯 번째 행까지다. 이 수는 조회 시점의 색인에 한정한다. 일부 후속 검색은 HTTP 429로 제한됐다.

| 자료 | 비교한 내용 |
|---|---|
| [Maennel–Vanhove 2610.10828v2](https://arxiv.org/abs/2610.10828v2) | 27–31쪽의 거울사상, 후손 및 미분방정식, 41–46쪽의 역함수 반경과 미확정 조건을 대조했다. [aiXiv 사본](https://aixiv.online/abs/2610.01266)의 PDF와 SHA-256이 같다. `c0873d714d0dc78cfc07149ff068d82f41a4045662756642c822be30e067ae1b` |
| [같은 저자의 2610.10821v2](https://arxiv.org/abs/2610.10821v2) | 57–59쪽의 낮은 차원 수렴 경계다. `065bfe15be1fb459e2cfe0f744ed9c6ef0743fa49625dc7f97f6a4a011f1190b` |
| [Matuzas, four-loop](https://doi.org/10.5281/zenodo.24122507) | 무한대 끝점과 Domb 급수다. `1186238cd667dddc57f39795cea843432b4e89cc244f1377182cd3c6d0f2e6d5` |
| [Matuzas, five-loop](https://doi.org/10.5281/zenodo.24139789) | 무한대 끝점의 두 번째 Domb 급수다. `336416242530d204dd4ce8383f0b1c04bacd7f52d26e24f3fc6647263885a2c9` |
| [Matuzas, every loop order](https://doi.org/10.5281/zenodo.24179055) | 무한대 끝점 상수와 진공 베셀 모멘트의 관계다. `4ee019596b064cd740d77cf8d4fd88abd48e337dd310d24855350b61e1b77c74` |
| [Matuzas, random-walk averages](https://doi.org/10.5281/zenodo.24247590) | 7쪽 정리 9와 8절의 밀도 반사를 참조했다. 이번 원고의 보조정리 3.1은 누적분포형을 직접 증명하고 필요한 양의 실축 전체의 연속을 보인다. `1625a4baea1b64dc8c4497939196e39aabc11efbf4cba97b9c0f76260168de9c` |

aiXiv에서 sunset, Vanhove, Maennel, sunset mirror를 추가로 검색했다. [Long](https://aixiv.online/abs/2612.04731)과 [Guetz](https://aixiv.online/abs/2612.07740)는 각각 값과 도함수의 대수적 관계 및 변형된 적분의 초월성에 관한 결과다. 이번에 확인한 범위에서는 원문 (11.5)의 전칭 증명이나 전체 후손의 반경을 결정하는 선행 결과를 찾지 못했다. 이 사실로 우선권이 확정되지는 않는다.
