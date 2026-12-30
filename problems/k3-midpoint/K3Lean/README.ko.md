# 4차 K3 곡면의 모서리 중점 문제 · Lean 4 검증 보고서 V3

[연구 문제 1번](../mirror-symmetry-problems.ko.md) · [V3 원고 PDF](../K3-midpoint-v3.pdf) · [V3 원고 TeX](../K3-midpoint-v3.tex) · [검사 대상](audit/theorems.txt) · [커널 검사 상태](audit/status.txt)

**세 점에서 측정한 오차의 선형 결합에 대해 로그 계수 $-1/(2\pi)$를 증명했다. 중점 한 곳의 오차가 같은 계수를 갖는지는 미해결이다.** 세 점 중 두 곳이 격자 밖에 있다는 사실도 Lean에서 증명했다. 아래에서 두 명제의 차이와 남은 증명 과제를 구체적으로 밝힌다.

**Model ID:** GPT-6 (exact ID unavailable)

## 1. 문제와 정규화

정사면체 경계 $B$와 격자 $B_k$를 다음과 같이 둔다.

$$
 B=\{x\in\mathbb R^4_{\ge 0}:\ \textstyle\sum_i x_i=1,\ \min_i x_i=0\},
 \qquad B_k=B\cap k^{-1}\mathbb Z^4.
$$

$\mu$는 $B$ 위의 정규화한 2차원 하우스도르프 확률측도이다. $y\in B$를 비용 $2x\cdot y+f_k(x)$가 가장 작은 $x\in B_k$의 셀에 배정한다. 모든 셀의 질량이 같고 $\min f_k=0$이 되도록 정한 가중치가 $f_k$이다. [Model.lean](K3/Model.lean)에서 양의 차수 $k$마다 존재와 유일성, 순열 대칭, 격자점 수 $2k^2+2$, 셀 질량 $1/(2k^2+2)$를 증명했다. [FacetArea.lean](K3/FacetArea.lean)의 `measure_coords`는 한 면 위 임의의 부분집합을 두 자유좌표로 보낸 평면 르베그 면적이 그 집합의 $\mu$ 질량의 두 배임을 보인다.

[Envelope.lean](K3/Envelope.lean)은 격자 밖에서도 값을 비교할 수 있도록 다음 확장을 정의한다.

$$
 U_k(y)=\min_{x\in B_k}(2x\cdot y+f_k(x)),\qquad
 V_k(z)=\sup_{y\in B}(U_k(y)-2z\cdot y).
$$

`V_grid`에 의해 $V_k|_{B_k}=f_k$이다. $V_k$의 균등극한을 $V$라 쓰고 $m=(1/2,1/2,0,0)$, $a_*=V(m)$, $k_r=6\cdot 2^r$로 놓는다. Lean의 `degree n`은 $2(n+1)$, `sample r`은 $3\cdot 2^r-1$이며 `degree_sample`이 $\mathrm{degree}(\mathrm{sample}(r))=k_r$를 보인다. `atMid (sample r)`이 $f_{k_r}(m)$, `limitWeight`가 $a_*$이다. 모든 로그는 자연로그다.

[Midpoint.lean](K3/Midpoint.lean)의 `K3.ProblemOne`은 짝수 차수 전체의 중점 수렴, 아래 극한, 우변의 음수성을 함께 요구한다. 남아 있는 명제는 아래의 극한이다.

$$
 \lim_{r\to\infty}\frac{k_r^2}{\log k_r}\bigl(f_{k_r}(m)-a_*\bigr)
 =-\frac{1}{2\pi}.
$$

## 2. 세 점에서 증명한 로그 계수

$h=1/k_r$, $P_r=k_r^2/\log k_r$로 두고, 중점에서 한 면 안으로 들어가는 선분을 따라 좌표와 오차를 정의한다.

$$
 X(u)=\left(\frac{1-u}{2},\frac{1-u}{2},u,0\right),\qquad
 e_r(u)=V_{k_r}(X(u))-V(X(u)).
$$

[Extension.lean](K3/Extension.lean)의 `K3.Edge.contrast_limit`는 추가 가정 없이 다음을 증명한다.

$$
 P_r\left(\frac{e_r(0)+e_r(h)}2-e_r(h/2)\right)
 \longrightarrow -\frac1{2\pi}.
$$

이 계수는 이산 함수의 정확한 아핀 구간과 연속 함수의 로그항에서 나온다.

1. [FirstRow.lean](K3/FirstRow.lean)과 [FirstSlope.lean](K3/FirstSlope.lean)에서 $0\le u\le h$이면 $V_{k_r}(X(u))=f_{k_r}(m)-L_ru$이고 $0<L_r<1$, $L_r\to1$임을 증명했다. [SecondRow.lean](K3/SecondRow.lean)은 기울기 후보의 최대값을 주는 격자점의 세 번째 정수 좌표가 1 또는 2임을 보인다.
2. [Bending.lean](K3/Bending.lean)의 `Edge.expansion`은 $u\downarrow 0$에서 $V(X(u))=a_*-u-(2/\pi)u^2\log u+O(u^2)$를 준다.
3. 세 점의 선형 결합에서 상수항과 일차항은 정확히 상쇄된다. 남는 값은 $b(h/2)-b(h)/2$이다. 여기서 $b(u)=V(X(u))-a_*+u$이다. 이 식에 2번의 전개를 대입하면 위 극한을 얻는다.

따라서 $c<1/(4\pi)$인 임의의 상수에 대해 충분히 큰 모든 $r$에서

$$
 \max_{u\in\{0,h/2,h\}}|e_r(u)|>c\,\frac{\log k_r}{k_r^2}.
$$

`Edge.boundary_lower`와 `Edge.max_divergence`는 이로부터 **경계 전체에서 쌍대 확장 $V_{k_r}$의 균등오차를 $O(k_r^{-2})$로 제한할 수 없음**을 보인다. [OffGrid.lean](K3/OffGrid.lean)에 따르면 $X(0)=m$은 격자점이고 $X(h/2),X(h)$는 모두 $B_{k_r}$ 밖에 있다. 따라서 어느 격자점의 오차가 이 하한을 만족하는지, 특히 $e_r(0)$의 부호가 무엇인지는 이 계산만으로 알 수 없다.

**미해결인 한 점의 오차를 분리한 식.** `Edge.problem_iff_height`는 다음 동치를 증명한다.

$$
 \mathrm{ProblemOne}
 \quad\Longleftrightarrow\quad
 P_r\left(\frac{e_r(0)-e_r(h)}{2}+e_r(h/2)\right)\longrightarrow 0.
$$

우변의 괄호를 세 점의 선형 결합에 더하면 정확히 $e_r(0)$이 된다. 우변의 수렴을 증명하면 중점 한 곳의 문제가 풀린다.

## 3. 연속 극한과 특이점 분석

| 증명한 결과 | 주요 Lean 파일 |
|---|---|
| 모든 차수에서의 균등 수렴과 명시적 오차 상계. $k\ge8000$이면 모든 $z\in\mathbb R^4$에서 $\lvert V_k(z)-V(z)\rvert\le100k^{-1/3}$. 중점값은 $1/486\le a_*\le1/3-2/8775$. | [Convergence](K3/Convergence.lean), [Rays](K3/Rays.lean), [Strict](K3/Strict.lean) |
| 연속 시험함수에 대한 격자 평균의 적분 수렴, 격자 최소화 쌍의 국소화, 연속 접촉 집합의 질량 부등식과 자기쌍대성 | [Quadrature](K3/Quadrature.lean), [Localization](K3/Localization.lean), [Hall](K3/Hall.lean), [SelfDual](K3/SelfDual.lean) |
| 각 점의 접촉 상대가 유일하다. 이 대응은 측도를 보존하는 위상동형이고 두 번 적용하면 항등이다. 각 면에서 $V$는 엄격히 볼록하며 경계점 $x$에서 확장의 프레셰 미분은 $z\mapsto-2z\cdot\mathrm{mirror}(x)$이다. | [Injective](K3/Injective.lean), [FoldContact](K3/FoldContact.lean), [Mirror](K3/Mirror.lean), [Derivative](K3/Derivative.lean) |
| 중점 좌표계의 부분 르장드르 변환, 직사각형 적분 항등식 두 개, 정칙성 및 반사 연장 | [Chart](K3/Chart.lean), [Partial](K3/Partial.lean), [FirstFlux](K3/FirstFlux.lean), [SecondFlux](K3/SecondFlux.lean), [Rectangular](K3/Rectangular.lean), [Corner](K3/Corner.lean) |

중점 근방에서 $X(u,s)=((1-u)/2+s,(1-u)/2-s,u,0)$으로 쓴다. $F(u,s)=V(X(u,s))/2+u/2$이고 $w$는 접선 방향의 기울기다. $s=S(u,w)$로 역변환한 뒤 $W(u,w)=F(u,S(u,w))-wS(u,w)$를 정의했다. $z=u+iw$에 대해 [RegularPart.lean](K3/RegularPart.lean)의 `analytic_even_decomposition`은 원점 근처의 오른쪽 반원판에서 다음 식을 준다.

$$
 W(u,w)=\operatorname{Re}\left(H(z)-\frac{z^2}{\pi}\operatorname{Log}z+\frac{z^2}{2\pi}\right).
$$

$H$는 원점 주변의 원판에서 정칙인 짝함수이고 $H(0)=a_*/2$이다. 로그를 곱한 항의 원점 값은 0이다. [LogField](K3/LogField.lean)와 [LogAsymptotic](K3/LogAsymptotic.lean)은 로그 주항과 적분 오차를 다룬다. [Tangent.lean](K3/Tangent.lean)의 `tangent_potential_limit`는 모서리 방향에서 $s\downarrow0$일 때 $(V(X(0,s))-a_*)\log(1/s)/s^2\to\pi/2$임을 보인다.

## 4. 중점 한 곳의 극한을 증명하기 위한 조건

[Green.lean](K3/Green.lean)과 [GreenEquation.lean](K3/GreenEquation.lean)에서 혼합 연속·차분 방정식의 내부식과 반사 경계식, 푸리에 적분의 중점값을 증명했다. $h>0$에서

$$
 G(h)=\frac{h^2}{4\pi}\left(\log\frac h4+\frac12\right).
$$

[Sample.lean](K3/Sample.lean)의 `sample_green_limit`는 $2P_rG(h)\to-1/(2\pi)$를 준다. [Convergence.lean](K3/Convergence.lean)의 `problem_one_iff_discrepancy`에 따르면 원문 문제에 필요한 나머지 추정은 $P_r(f_{k_r}(m)-a_*-2G(h))\to0$과 동치다.

### 비교 가중치와 두 흐름

[Comparison.lean](K3/Comparison.lean)의 `Trial.exists_stable`은 충분히 큰 각 $r$에서 대칭인 비교 가중치 $t$를 구성한다. 이 가중치의 모든 셀이 비어 있지 않고 중점값은 $a_*+2G(h)$, 면 무게중심 값은 0이다. [Activate](K3/Activate.lean)는 셀의 질량을 유지하며 모든 셀이 비어 있지 않도록 가중치를 조정하고, [Canonical](K3/Canonical.lean)과 [ConeInterfaces](K3/ConeInterfaces.lean)는 비교 셀에서 그래프를 구성해 안정성 부등식을 증명한다. [MeanControl](K3/MeanControl.lean)은 평균 오차를 제어한다.

남은 충분조건 `FlowBounds`는 **격자 차수와 무관한 하나의 상수** $C\ge0$에 대해, 충분히 큰 각 $r$에서 아래 두 흐름을 갖는 비교 가중치가 존재한다는 명제다. [FlowControl.lean](K3/FlowControl.lean)의 `ApproxFlow`에서 발산 오차는 각 꼭짓점에서의 절댓값이고 비용은 $\sum_e q_e^2/w_e$이다.

| 그래프에서 근사할 발산 | 발산 오차 상계 | 비용 상계 |
|---|---|---|
| 각 비교 셀의 질량과 목표 질량 차의 두 배 | $Ch^4$ | $C^2h^4$ |
| 중점의 단위 점원과 면 무게중심의 단위 흡수원 | $Ch^2\sqrt{\log k_r}$ | $C^2\log k_r$ |

`Trial.error`는 이 두 추정과 충분히 작은 $h$에서 오차의 나머지를 $48544C^2h^2\sqrt{\log k_r}$ 이하로 제한한다. 국소 자료로부터 두 추정을 얻는 경로도 있다. [AngleFlow](K3/AngleFlow.lean), [Packing](K3/Packing.lean)과 [Comparison](K3/Comparison.lean)에서 증명한 논리 관계는 다음과 같다.

$$
 \mathrm{LocalBounds}\Longrightarrow\mathrm{FlowBounds}\Longrightarrow\mathrm{ProblemOne}.
$$

실제 비교 셀에서 두 흐름의 균일한 상계를 확보하거나, 이를 보장하는 국소 자료를 모든 충분히 큰 격자에 구성하는 단계가 남는다. `LocalBounds`와 `FlowBounds`는 정리의 명시적 가정이다. `Trial.exists_stable`은 이 조건들을 보장하지 않는다. 기존의 `MissingBridge`와 `SampleInput`을 이용한 조건부 추론도 그대로 제공한다. [국소 셀](notes/LocalCells.md)과 [에너지](notes/Energy.md) 노트는 이 접근의 수학적 배경을 설명한다.

### 보충 계산

[이동한 테일러 식](notes/Shift.md)은 비교항의 중점값을 유지하면서 중점 근처의 잔차를 두 방향의 차로 분해하는 방법을 제시한다. [CheckShift.py](notes/CheckShift.py)는 이 식에서 소거되는 테일러 계수를 기호 계산으로 검산한다. 별도 계산에만 SymPy 1.14.0이 필요하다. 이 두 파일은 커널 검사 대상 밖이며 기하 추정의 모든 가정을 증명하지 않는다.

### 격자값만 쓰는 다른 판정법

[Dyadic.lean](K3/Dyadic.lean)의 `problem_one_iff_slope`는 $a_r=f_{k_r}(m)$, $B_r=\log(k_r)/k_r^2$일 때 $(a_r-a_{r+1})/(B_r-B_{r+1})\to-1/(2\pi)$와 문제 1번이 동치임을 보인다. 세 격자 추정량의 수렴을 전제로 한 충분조건도 있다. 유한 개 격자에서 계산한 수치만으로는 이 수렴을 결론낼 수 없다.

## 5. 검사 범위와 재현 방법

[루트 모듈](K3.lean)과 `K3/`의 81개 모듈을 합쳐 82개 모듈을 읽었다. [공개 정리 목록](audit/theorems.txt)과 [선언별 공리 출력](audit/axioms.log)에 같은 1,431개 이름이 한 번씩 나온다. 여기에는 Lean이 자동 생성한 전개식과 보조정리도 포함된다.

| `#print axioms`가 보고한 의존성 | 선언 수 |
|---|---:|
| `propext`, `Classical.choice`, `Quot.sound` | 1,424 |
| `propext`, `Quot.sound` | 4 |
| `propext` | 2 |
| 공리 없음 | 1 |

두 모듈에서 자동 생성한 동일한 등식 이름 K3.Chart.F.eq_1은 형식의 일치까지 검사해 한 번 집계했다. 이 목록에는 `sorryAx`나 사용자 정의 공리가 없다. 정리의 인자로 받은 가정은 공리 집계에 나타나지 않는다. 예를 들어 `problem_one_of_flow_bounds`의 타입은 `FlowBounds → ProblemOne`이다. [주요 선언](audit/statements.log), [주요 선언 26개의 프로젝트 내부 의존성](audit/dependencies.log), [결론 검사](audit/conclusions.log)를 함께 확인할 수 있다. 결론 검사는 최상위 인자를 벗긴 뒤 결론의 이름이 정확히 `K3.ProblemOne`인 선언을 검색한다. 이번 검사에서 일치한 선언은 7개이며 모두 추가 가정이 있다. 동치인 다른 표현까지 탐색하지는 않는다.

이번 묶음은 기본 커널의 최초 검사와 압축본 재검사, leanchecker-paranoid와 Nanoda 검사를 모두 통과했다. **커널 검사 상태**는 [status.txt](audit/status.txt)에 기록된다. [검증 스크립트](scripts/kernel_audit.py)는 빌드와 공리 검사 후 `leanexport`로 정리와 그 전이적 의존성을 내보낸다. 모든 대상의 포함 여부와 공리 허용 목록을 확인한 뒤 빈 초기 환경에서 `leanchecker --from-export`를 실행한다. [빌드 로그](audit/build.log), [소스 해시](audit/sources.sha256), [기본 커널 로그](audit/kernel.log)를 참조할 수 있다. 보관된 증명항의 재검사와 추가 검사기 결과는 각각 [replay.log](audit/replay.log), [paranoid.log](audit/paranoid.log), [nanoda.log](audit/nanoda.log)에 기록된다.

**보관된 증명항을 다시 검사하려면** Lean 4.35.0 공식 도구 모음, Bash, Python 3.9 이상을 준비하고 전체 묶음의 디렉터리 구조를 유지한 채 다음 명령을 실행한다. 이 경로는 Mathlib 다운로드와 소스 재빌드를 생략한다.

```bash
cd K3Lean
bash verify.sh --replay
bash crosscheck.sh
```

기본 파일은 `../K3-kernel.ndjson.gz`이다. 다른 위치의 증명항 파일은 `K3_EXPORT`로 지정한다. 두 스크립트는 저장된 상태와 해시를 대조한다. 두 번째 스크립트는 같은 증명항을 `leanchecker-paranoid`와 `nanoda_bin`으로 추가 검사한다.

**소스에서 재구축하려면** `K3Lean` 디렉터리에서 아래 명령을 실행한다. 첫 빌드에는 고정된 의존성과 Mathlib 캐시를 받을 인터넷 연결이 필요하다. 이 작업은 검사 로그와 증명항 파일을 새로 쓴다.

```bash
bash verify.sh
lake env lean audit/Statements.lean
lake env lean audit/Dependencies.lean
lake env lean audit/Conclusions.lean
```

## 6. 출처와 버전

[Berglund 등](https://arxiv.org/abs/2612.10751v1), [Andreasson 등](https://arxiv.org/abs/2403.01620v2), [Viktor Mirjanić의 Posture](https://github.com/mirjanic/posture/tree/8418e8c2e27ad3e542f5a0f77d1ef2a3053a96ef/lean/Posture)를 참고했다. 유한 문제에 필요한 Posture 소스 14개를 [MIT 라이선스](Posture/LICENSE)와 함께 포함했다. Posture의 지표가 정수 벡터 $\alpha=kx$이므로 비용과 가중치를 모두 $k$로 나눈다. `cell_unscale`에서 이 변환이 셀을 보존함을 확인한다.

- Lean 4.35.0 · `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`
- Mathlib v4.35.0 · `56a005855ea17e0b0958f73ec801ae140b0a1679`
- Posture · `8418e8c2e27ad3e542f5a0f77d1ef2a3053a96ef`
- 이전 V2 원고 `K3-midpoint-v2.tex`의 SHA-256 · `b715724cdc83498e98d83c665ddc320359e781996635978c90eb63909d08e8cf`

원고는 연구 증명안이다. 형식적으로 확인된 범위는 위의 Lean 선언과 그 가정으로 판단할 수 있다.
