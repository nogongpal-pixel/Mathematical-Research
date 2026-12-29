# 90도 회전대칭 N-퀸 해의 개수

Jeongmu Ryu · [Hexagon 18번 2항](https://hexagonmath.org/pdf/2612.08091v1#page=38) · Lean 4.19.0 · 세 번째 검증본

[주정리](Main.lean) · [유리수 구간과 극한](GridPrecision.lean) · [증명 안내](Proof.ko.md) · [검증 기록](verification.txt) · [검사 대상](targets.txt)

**두 수열의 정규화된 거듭제곱근이 수렴한다.** 회전대칭 해의 개수를 $a(n)$으로 쓴다. $n=4k$와 $n=4k+1$을 섞어서 보아도 $k\to\infty$일 때

$$
\frac{\sqrt[k]{a(n)}}{n}\longrightarrow \lambda_{\rm grid},
\qquad
\frac{\sqrt[k]{a(n)/2^k}}{n}\longrightarrow \frac{\lambda_{\rm grid}}{2},
\qquad
\frac{13}{100}<\lambda_{\rm grid}<\frac{249}{1250}.
$$

여기서 $\lambda_{\rm grid}$는 [유한한 유리수 격자 전체에 대한 부등식](GridCuts.lean)으로 정의한다. 정의에 퀸 배치의 개수는 들어가지 않는다. $n=4k+2,4k+3$에서는 해가 없다.

### Lean이 확인한 명제

[`quarter_turn_growth`](Main.lean)는 임의의 양의 정수 $p$를 주면 $0<i$, $2p<b$인 정수 $i,b$와 어떤 $N$이 존재한다고 말한다. 구간의 양 끝점은 격자 상수의 아래와 위에 있으며, $n\ge N$이면서 $n\bmod4\in\{0,1\}$인 **모든** 판에 대해 $k=\lfloor n/4\rfloor$로 두면 다음이 성립한다.

$$
\begin{aligned}
(in)^k &\le b^k a(n) \le ((i+2)n)^k,\\
(in)^k &\le (2b)^k \big(a(n)/2^k\big) \le ((i+2)n)^k.
\end{aligned}
$$

첫째 줄에서 $k$제곱근을 취하고 $bn$으로 나누면 첫 수열은 $i/b$와 $(i+2)/b$ 사이에 있다. 구간 폭은 $2/b<1/p$다. 둘째 줄은 양 끝점을 2로 나눈 구간을 준다. 예컨대 $p=1000$이면 두 구간의 폭이 각각 $0.001$, $0.0005$보다 작아진다. 정리는 구간과 시작점의 존재를 보인다. 실용적인 $N$의 값은 제공하지 않는다.

이것이 위 극한식의 정수 부등식 표현이다. Lean에서는 실수와 로그를 도입하지 않고 유리수의 비교와 정수 거듭제곱을 사용했다. 통상적인 점근 표기로는 $a(n)=(n\lambda_{\rm grid})^k\exp(o(k))$이다. 이 정밀도로는 $a(n)/(n\lambda_{\rm grid})^k\to 1$까지 추론할 수 없다.

| Lean 정리 | 검증한 내용 | 추가 수학 가정 |
|---|---|---|
| `count_exact` | 가능한 크기와 정확한 $2^k$ 인수 | 없음 |
| `numerical_interval` | 두 수열의 수치 상하한 | 없음 |
| `QueensFold.approximation` | 모든 충분히 큰 판에 필요한 초기 가중치 | 없음 |
| `QueensV.vertex_theorem` | 선택 한 단계의 최대 변화와 가중 평균 변화 | 없음 |
| `grid_limits` | 격자 상수와 그 절반에 대한 두 수열의 모든 유리수 비교 | 없음 |
| `quarter_turn_growth` | 두 나머지와 두 수열에 동시에 적용되는 임의 정밀도의 구간 | 없음 |
| `grid_comparison` | $\log a(n)=\tfrac14\log Q(n)+o(k)$에 해당하는 비교 | `OrdinaryRoots Below Above` |

마지막 행의 $Q(n)$은 대칭 조건이 없는 일반 N-퀸의 해 개수다. 일반 N-퀸에 대한 독립적인 극한 정리와 Simkin 상수의 수치 근삿값은 이번 Lean 검증에 포함하지 않았다. [보충 자료 9절](Bridge.ko.md)은 그 연결을 문헌을 사용해 설명한다.

## 1. 무엇을 세었나

한 변이 $n$칸인 판에 서로 공격하지 않는 퀸 $n$개를 놓는다. 판을 90도 돌려도 놓인 칸의 집합이 같아야 한다. 좌표 집합이 다르면 별개의 해로 센다. 그 개수를 $a(n)$이라 하고, $k=\lfloor n/4\rfloor$라 하자.

[Residues.lean](Residues.lean)의 `BoardN`은 좌표를 중심 기준으로 두 배 하여 반쪽 칸도 정수로 다룬다. 회전 대칭 덕분에 행과 한 방향 대각선의 유일성에서 열과 반대쪽 대각선의 유일성도 따라온다. `CountsN n a`는 모든 해를 중복 없이 빠짐없이 나열한 목록의 길이가 $a$라는 뜻이다. `countsN_iff`는 이 정의가 코드의 `total n`과 일치함을 증명한다. [Scale.lean](Scale.lean)의 $Q(n)$은 회전 조건을 뺀 일반 N-퀸 해의 개수다.

## 2. 별도의 추정이나 문헌 정리 없이 검증된 결과

### 모든 크기의 해 존재 조건

[Examples.lean](Examples.lean)의 `board_exists_iff`와 [Main.lean](Main.lean)의 `count_exact`가 다음을 보인다.

$$
a(n)>0\quad\Longleftrightarrow\quad
n\bmod4\in\{0,1\}\quad\text{이고}\quad n\notin\{8,9\}.
$$

| $n$ | 0 | 1 | 4 | 5 | 8 | 9 | 12 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $a(n)$ | 1 | 1 | 2 | 2 | 0 | 0 | 8 | 8 |

크기 0의 판은 빈 배치를 하나로 센다. 표의 값은 `initial_counts`에서 Lean 커널이 직접 검증한다.

### 정확한 인수와 유한 상하한

$n=4k+r$, $r\in\{0,1\}$, $c=1-r$라 하자. 하나의 회전 궤도는 서로 다른 두 거리 번호 $i<j$를 쓴다. 그 궤도의 두 양의 대각선 번호는 $j-i,\ i+j-c$다. $1,\dots,2k$를 둘씩 묶어 이 대각선 번호 $2k$개가 전부 다른 짝짓기의 수가 $B(k,c)$다. 각 쌍마다 두 방향을 독립적으로 선택한다.

$$
a(n)=2^k B(k,c),\qquad a(n)/2^k=B(k,c).
$$

[Geometry.lean](Geometry.lean), [Orient.lean](Orient.lean), [Count.lean](Count.lean)이 이 대응과 중복 없는 계수를 증명한다. $k\ge4$이면

$$
2^k\le a(n)\le 2^k(2k-1)!!\le (4k)^k.
$$

두 상한은 `board_sandwich`와 [Bounds.lean](Bounds.lean)의 `odd_le`에서 얻는다. 하한에는 기존의 보편 짝짓기 구성과 [Seeds.lean](Seeds.lean)의 구체적인 초기 짝짓기를 재사용했다.

### 기존 계승 비교가 주는 상한

[Main.lean](Main.lean)의 **`QueensGrowth.eventual_count`** 는 어떤 $n_0$가 존재하여 모든 $n\ge n_0$ 중 $n\bmod4\in\{0,1\}$인 경우에 다음을 증명한다.

$$
\boxed{2^k\le a(n),\qquad 5^k a(n)\le n^k,\qquad
10^k\big(a(n)/2^k\big)\le n^k.}
$$

따라서 첫 번째 정규화된 $k$제곱근 $a(n)^{1/k}/n$의 상극한은 $1/5$ 이하이고, 두 번째 것은 $1/10$ 이하다. Lean 명제는 위의 정수 부등식으로 쓰였다. $1/5$는 상한이다. 극한값의 등식이나 작은 판에 바로 적용되는 추정은 여기서 얻을 수 없다.

1. 실제 쌍에 보조 꼭짓점을 붙여 모든 꼭짓점이 덮이게 한다. 원래 짝짓기 하나에서 순서를 가진 기록이 $(2k)!(3k)!$개 나온다.
2. 실제 쌍에 가중치 2, 보조 쌍에 가중치 1을 준다. 전체 가중치는 $12k^2$ 이하이고 예외 후보가 최대 $11k$개이므로 그 가중치는 $22k$ 이하다.
3. [Chain.lean](Chain.lean)의 연쇄 부등식으로 각 단계의 선택지를 센다. [ShiftBound.lean](ShiftBound.lean)은 공개가 끝날 무렵의 오차를 계승의 비로 제어한다.
4. [Unconditional.lean](Unconditional.lean)의 `unconditional_upper`는 고정된 양의 정수 $d$와 충분히 큰 $k$에 대해 다음을 준다.

$$
\left(a(n)^3 ((2k)!)^3 ((3k)^{3k})^5\right)^d
\le 2^{3k}\left((4k)^{9k}((3k)!)^5\right)^d .
$$

5. [Euler.lean](Euler.lean), [Ratio.lean](Ratio.lean), [Twenty.lean](Twenty.lean), [Fifth.lean](Fifth.lean)에서 $j\mapsto(1+1/j)^j$의 단조성을 이용해 계승을 없앤다. 마지막 수치 비교에는 $b=512$, $d=2048$을 쓴다. 스털링 근사, 부동소수점 계산, 일반 N-퀸의 점근식을 사용하지 않는다.

## 3. 격자 상수와 정확한 성장률

### 더 강한 상한

[GridDefs.lean](GridDefs.lean)은 한 행과 한 열의 합이 1이고 각 대각선의 합이 1 이하인 유리수 격자를 정의한다. [GridCuts.lean](GridCuts.lean)은 칸과 두 방향 대각선 여유분의 엔트로피를 이용해 상수의 위아래를 가르는 유리수 조건을 만든다. 이 정의에는 일반 해나 대칭 해의 개수가 들어가지 않는다. 수식은 [보충 문서 1절](Bridge.ko.md)에 있다.

[GridTheorem.lean](GridTheorem.lean)의 `actual_upper`는 두 수열의 상한을 이 조건으로 검증한다. [TightGrid.lean](TightGrid.lean)은 대각선 여유분의 목록을 정규화하여 엔트로피의 상한을 얻는다. [EulerCross.lean](EulerCross.lean)과 [GridNumeric.lean](GridNumeric.lean)은 양의 정수 $r$에 대해 $4/(1+1/r)^{3r}$가 상한으로 충분함을 증명한다. $r=8192$로 놓으면 이 값은 $249/1250$보다 작다. 모든 계산은 정수로 검사했다.

[GridWitness.lean](GridWitness.lean)은 7×7 격자의 모든 칸에 $1/7$을 넣어 $0.13$이 격자 상수보다 작음을 보인다. [GridPrecision.lean](GridPrecision.lean)의 `grid_interval`을 적용하면 이 수치를 실제 해의 개수에 대한 하한으로 바로 옮길 수 있다. [Main.lean](Main.lean)의 `numerical_interval`은 충분히 큰 $n=4k,4k+1$에서 다음 네 부등식을 준다.

$$
\begin{aligned}
(13n)^k &\le 100^k a(n), &1250^k a(n)&\le(249n)^k,\\
(13n)^k &\le 200^k(a(n)/2^k), &2500^k(a(n)/2^k)&\le(249n)^k.
\end{aligned}
$$

### 하한의 두 핵심 증명

1. [FoldTheorem.lean](FoldTheorem.lean)의 `QueensFold.approximation`은 유리수 격자를 세분하고 판의 경계를 잘라, 모든 충분히 큰 판에서 [Balanced](Balanced.lean)와 [EnergyAt](WeightEnergy.lean)을 만족하는 정수 가중치를 만든다.
2. [VertexTheorem.lean](VertexTheorem.lean)의 `QueensV.vertex_theorem`은 [VertexInput](Observable.lean)을 증명한다. 한 단계에서 서로 충돌하는 간선을 세어 관측량의 변화와 그 가중 평균을 제한한다.

두 증명을 연결하는 방법은 [증명 안내](Proof.ko.md)에 정리했다. 이후 단계는 다음과 같다.

| 단계 | Lean에서 확인한 사실 | 관련 파일 |
|---|---|---|
| 초기 상태 | 거리 번호마다 가중치를 더하면 전체 간선 가중치의 두 배이고 초기 검사가 통과한다. | [BalancedSum](BalancedSum.lean), [Observable](Observable.lean) |
| 한 단계 | 네 꼭짓점의 충돌을 이용해 생존 확률을 제한한다. | [VertexBounds](VertexBounds.lean), [FieldConversion](FieldConversion.lean) |
| 중단 | 중심화한 변화량에 대한 유한 확률 부등식과 그론월 부등식으로 조기 중단을 제어한다. | [AzumaCenter](AzumaCenter.lean), [TrackBound](TrackBound.lean), [Gronwall](Gronwall.lean) |
| 교체 | 초기 후보 수를 세고 후보가 사라지거나 생기는 효과를 추정한다. | [SwitchAbundance](SwitchAbundance.lean), [SwitchRegular](SwitchRegular.lean) |
| 완성 | 긴 부분 짝짓기를 완성하고 같은 결과가 중복되는 횟수를 제한한다. | [Completion](Completion.lean), [PathBound](PathBound.lean) |
| 하한과 극한 | 계승 부등식과 선택 기록의 엔트로피를 비교하고 고정된 유리수 차이로 오차를 흡수한다. | [DirectCount](DirectCount.lean), [GridLower](GridLower.lean), [GridLimit](GridLimit.lean) |

[RootLimit.lean](RootLimit.lean)의 `RootTests`는 $a/b$가 목표 극한보다 작을 때 충분히 큰 모든 $k$에서 $(an)^k\le b^k X(k)$이고, 더 클 때 반대 부등식이 성립한다는 뜻이다. $n=4k+1-c$이며 $c=0,1$을 각각 사용한다. [Scale.lean](Scale.lean)의 `SameRate`는 모든 고정 양의 정수 $m$에 대해 두 수열의 $m$제곱끼리 충분히 큰 $k$에서 양방향으로 $2^k$배 이내라는 뜻이다.

일반 해와 비교하는 `grid_comparison`에는 [OrdinaryRoots](RootLimit.lean)가 더 필요하다. 보충 문서 9절에서 [Simkin의 논문](https://arxiv.org/abs/2107.13460v3)을 사용해 연속 최댓값과 유리 격자 상수의 연결을 설명한다. Lean의 `grid_comparison`은 일반 해의 극한을 명시적인 가정으로 받는다. `quarter_turn_growth`와 `grid_limits`는 그 가정을 사용하지 않는다. 이전 버전의 별도 증명 경로와 해당 입력은 [Obligations.ko.md](Obligations.ko.md)에 보존했다.

## 4. 별도 경로로 얻은 조건부 결과

[FiveBlocks.lean](FiveBlocks.lean)의 다섯 블록 구성과 [Toroidal.lean](Toroidal.lean)의 분류는 무조건 증명했다. [BlockLower.lean](BlockLower.lean)의 `ToroidalLower`는 6과 서로소인 충분히 큰 $n$에서 토러스 N-퀸 해의 수 $T(n)$이 $n^n\le C^nT(n)$을 만족한다는 가정이다. 이는 [Bowtell–Keevash, 정리 1.2](https://arxiv.org/abs/2109.08083)의 약한 귀결이며 외부 정리 자체는 형식화하지 않았다.

이 가정만으로 [LogLeading.lean](LogLeading.lean)의 `power_bounds`와 `leading_quarter`를 얻는다. $a(n)$과 $a(n)/2^k$ 각각의 로그가 $k\log k+O(k)$라는 정수 거듭제곱 형태다. $k$에 비례하는 항의 정확한 계수까지는 결정하지 않는다. 3절의 증명만으로 두 수열에 대해 이 로그 성장률보다 정밀한 결과를 얻는다. 토러스 하한은 2절과 3절의 증명에 쓰이지 않는다.

## 5. 재검증

Lean 4.19.0과 Python 3가 있는 환경에서 압축을 풀고 이 폴더 안에서 실행한다. Lean 표준 라이브러리만 사용한다.

```sh
python3 check.py
```

스크립트는 빈 임시 폴더에 모든 증명 모듈을 컴파일하고 경고도 오류로 처리한다. [Replay.lean](Replay.lean)은 [targets.txt](targets.txt)의 정리와 그 의존 선언을 모아 신뢰 수준 0의 빈 커널 환경에서 다시 검사한다. 허용하는 공리는 Lean의 표준 공리 `propext`, `Classical.choice`, `Quot.sound`뿐이다. 조건부 정리에서 입력으로 받은 명제는 정리의 타입에 그대로 나타난다. 공리 검사는 그런 입력의 참을 증명하지 않는다.

이번 검증에서는 빈 임시 폴더에서 238개 증명 모듈을 두 단계로 빌드했다. 두 번째 단계에서는 모든 소스와 의존 파일의 해시를 다시 계산했다. 검증 대상은 공개 정리 1,011개이며 의존 관계를 합쳐 총 7,016개 선언을 재검사했다. 별도 검사 프로그램인 [Replay.lean](Replay.lean)은 증명 모듈 수에서 제외했다. 1,011개 중에는 표의 `grid_comparison` 같은 조건부 정리도 있다.

압축 파일을 푼 뒤 이 폴더에서 `sha256sum -c SHA256SUMS`로 개별 파일이 검사본과 일치하는지 확인할 수 있다.

연구 초안과 형식화는 Jeongmu Ryu의 요청에 따라 OpenAI Codex가 작성했다. 문헌 우선권과 동료 심사는 이 검증의 범위에 들어가지 않는다.
