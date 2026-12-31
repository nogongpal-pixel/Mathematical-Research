# 거울대칭 연구와 Lean 검증

**Model ID:** GPT-6 (exact ID unavailable)

[English](README.md) · [거울사상 논문](paper/mirror-maps.pdf) · [같은 주기 논문](paper/equal-periods.pdf) · [하우스도르프 모멘트 논문](paper/hausdorff.pdf) · [칼라비–야우 지수](paper/index.pdf) · [선셋 적분](paper/sunset-radius.pdf) · [격자 삼각형](paper/triangles.pdf) · [조사 기록](survey/README.ko.md) · [Lean 소스](lean/MirrorPeriods) · [커널 검사 결과](lean/audit/status.txt) · [원고별 검증 범위](notes/kernel-coverage.ko.md)

거울대칭에서 나오는 두 종류의 거울사상에 대해 **정수성은 성립하고, 일반적인 비음수성은 깨진다.** 부호가 깨지는 이유는 로그를 만들 때 분모와 분자의 계수를 곱해 빼는 항이 예상보다 많아질 수 있기 때문이다. 한편 로랑 다항식의 고전 주기는, 모든 차수를 알아도 3차원 대칭 보행의 뉴턴 다면체를 결정하지 못한다.

## 어떤 문제에 답했는가

| 원문 | 이번 결과 | Lean 정리 |
|---|---|---|
| [Bleau–Sheridan 추측 A(1), B](https://arxiv.org/pdf/2409.07601v3#page=4) | 원문의 Fano 조건 아래 두 거울사상의 각 성분이 정수 계수를 갖는다. 진짜 거울사상에서 허용하는 음수 지수도 포함한다. | [`Rows.conjecture_A1`, `Rows.conjecture_B`](lean/MirrorPeriods/Integrality.lean) |
| [같은 논문 추측 A(2)](https://arxiv.org/pdf/2409.07601v3#page=4) | 거짓이다. 서로 다른 일곱 벡터를 갖는 4차원 Fano 자료에서 로그와 지수급수에 각각 $-4$가 나온다. | [`BS.negative`, `BS.not_conjecture_A2`](lean/MirrorPeriods/Counterexample.lean) |
| 비음수성을 보장하는 추가 조건 | 민코프스키 합이 반사적이면 성립한다. 특히 nef 분할에 적용된다. 행이 하나인 경우에는 Fano 가정도 필요 없다. | [`Rows.positivity_reflexive`](lean/MirrorPeriods/Reflexive.lean), [행 생략 조건](lean/MirrorPeriods/Omission.lean) |
| [Adolphson–Sperber 추측 6.3](https://arxiv.org/pdf/1402.5173v1#page=16) | 기준점과 나머지 점에 대응하는 모든 개별 Cayley 좌표가 정수 계수를 갖는다. 원 변수에서의 단항식 인자를 포함한다. | [`AS.conjecture_6_3`](lean/MirrorPeriods/AdolphsonSperber.lean) |
| [Belmans–Galkin–Mukhopadhyay 질문 6.10](https://arxiv.org/pdf/2610.08348v1#page=18) | 임의의 $n$에 대해, 모든 귀환확률이 같고 모양은 서로 다른 균등 대칭 보행 $2^n$개를 구성했다. 모두 차원은 3, 꼭짓점은 12개다. | [`Walk.large_family`, `Walk.not_question_6_10`](lean/MirrorPeriods/Walk/Family.lean) |
| [Krattenthaler–Rivoal arXiv판 추측 1.9](https://arxiv.org/pdf/1102.5375v1#page=7) | 정준좌표의 모든 차수에서 부호를 결정했다. | [`Moments.kr_signs`](lean/MirrorPeriods/Moments/Signs.lean) |
| [Esser–Totaro 추측 7.4](https://arxiv.org/abs/2308.08034v4) | 159, 254, 764, 892차원에서 공약수가 있다. 약분 뒤에도 실베스터 수열에 대한 로그 성장 지수는 정확히 2다. | [`Index.four_losses`, `Index.quotient_order`](lean/MirrorPeriods/Index/Charges.lean), [성장 하한](lean/MirrorPeriods/Index/Growth.lean), [극한](lean/MirrorPeriods/Index/IndexLimit.lean) |
| [Maennel–Vanhove 식 (11.5)](https://arxiv.org/pdf/2610.10828v2#page=44) | 모든 $n\ge4$에서 로그 퍼텐셜은 $u=n^2$에서만 최대다. 역함수 반경을 해석적으로 결정했다. | [`Sunset.condition_11_5`](lean/MirrorPeriods/Sunset/Potential.lean), [`Sunset.mirrorInverse_radius`](lean/MirrorPeriods/SunsetExtra/Radius.lean) |
| [Gräfnitz 추측 1.46](https://arxiv.org/pdf/2503.18661v1#page=22) | 변 하나를 고정하거나 두 변의 차이를 고정할 때 분할쌍 개수의 주기성과 최적 범위를 구했다. | [고정된 변](lean/MirrorPeriods/Triangles/Insertion.lean), [고정된 차이](lean/MirrorPeriods/Triangles/Diagonal.lean), [최적성](lean/MirrorPeriods/Triangles/Sharp.lean) |
| [Gräfnitz 추측 1.32](https://arxiv.org/pdf/2503.18661v1#page=16) | $t≥1$일 때 변 길이 $4,4t+5$에서 실현할 수 없는 분할쌍이 있다. | [`Triangles.nonrealizable`](lean/MirrorPeriods/Triangles/Obstruction.lean) |

정리 이름 앞에는 공통으로 `MirrorPeriods.`가 붙는다. 추측 번호는 표에 연결한 원문 버전을 따른다. 논문과 코드는 OpenAI Codex가 작성하고 자체 검토한 연구 초안이다. 독립 전문가 심사와 연구 우선권 판정은 남아 있다.

**선행 연구**도 확인했다. 거울사상은 [Tang](https://aixiv.online/abs/2611.00016)과 [Chen](https://doi.org/10.5281/zenodo.25549796), 대칭 보행은 [DannyExperiments](https://doi.org/10.5281/zenodo.24666177), 모멘트 부호는 [Pineda Montoya 정리 A](https://aixiv.online/abs/2612.12004)에 대응하는 결과가 있다. 159차원 반례는 [Esser–Totaro의 갱신 기록](https://arxiv.org/abs/2308.08034v4)이 명시한 Jihao Liu의 결과다. 아래 원고는 자체 증명과 Lean 검증을 제공한다.

## 증명의 핵심

### 격자 삼각형

[6번째 원고](paper/triangles.pdf)에서 수치 조건을 만족하는 분할쌍과 실제 다항식 수를 비교한다. $a≥5$일 때 변의 길이가 $a,2a+1$인 경우 실제 다항식은 4개다. 후보 수는 $a$의 제곱근에 대해 지수적으로 늘어난다. [후보 수의 로그 성장률](lean/MirrorPeriods/TrianglesExtra/Colors.lean)을 Lean으로 증명했다. 실제 다항식 분류는 [검증 범위](notes/kernel-coverage.ko.md)를 참고한다.

[LaTeX 원고](paper/triangles.tex) · [선행 문헌 점검](notes/triangles-literature.ko.md)

### 선셋 적분의 거울좌표

평면의 균등한 단위 보행 $n$걸음의 거리 제곱을 $q$라 하자. $n\ge4$이면 $\mathbb E(1-q/n^2)^{-1}\le128845/65536<2$다. 이 상계와 로그의 오목성으로 원문의 충분조건이 성립한다. [원고](paper/sunset-radius.pdf)에서 모든 대각선 후손 생성함수의 정확한 수렴반경과 어느 차수 이후의 부호 교대도 증명한다. 후자는 복소해석과 [1,890개 정수 구간 계산](checks/sunset/README.md)을 사용한 별도 결과다.

[검토 기록](notes/sunset-audit.ko.md) · [LaTeX 원고](paper/sunset-radius.tex)

### 칼라비–야우 몫의 지수

Esser–Totaro–Wang의 몫에서 체적 형식에 대한 군 작용의 핵 크기를 공약수로 표현한다. 이 공약수가 1보다 클 수 있어도 실제 지수 $I_n$은 $\log I_n/\log(s_n-1)\to2$를 만족한다. 이 결과는 모든 차원에서의 최대 지수를 결정하지 않는다. 전치된 전하 방정식 이후의 위수와 극한, 다항식 크기의 정량 추정, [체적 형식의 변환](lean/MirrorPeriods/IndexExtra/Volume.lean)까지 Lean으로 검증했다.

[검토 기록](notes/index-audit.ko.md) · [LaTeX 원고](paper/index.tex)

### 정준좌표의 부호

[하우스도르프 모멘트 연구 기록](notes/hausdorff-audit.ko.md)에서 유한 격자로 근사하고 극한을 취하는 증명은 Lean으로 확인했다. 이후 실수 매개변수에 대한 [필요충분조건](lean/MirrorPeriods/MomentsExtra/NegativeAxis.lean)과 [단사성](lean/MirrorPeriods/MomentsExtra/Sector.lean)도 확인했다.

### 거울사상

거울사상의 성분은 선두 단항식과 상수항이 1인 급수의 곱이다. 정수성 증명에서는 급수의 로그를 정규화된 상수항으로 쓴다. Fano 조건은 축소한 다면체의 내부 격자점을 0 하나로 제한한다. 이 성질을 프로베니우스 전개에 적용하면 모든 소수에서 합동식을 얻는다. 오일러 곱을 이용해 정수성으로 옮긴다.

부호 반례는 $u=e_1+e_2$로 놓고 아래 네 행을 택하면 된다.

$$
(e_1,e_2),\quad (e_3,u-e_3),\quad (-u+e_4,-u),\quad (-e_4).
$$

세 번째 행 첫 성분의 로그에서 일곱 변수를 한 번씩 곱한 단항식의 계수는 $4-4-4=-4$다. 로그의 모든 항은 세 번째 행 둘째 변수를 포함하므로, 지수화할 때 로그의 제곱 이상은 이 단항식에 기여하지 않는다. [원고 2–3쪽](paper/mirror-maps.pdf#page=2)에서 여섯 항의 표와 Fano 조건 검증을 확인할 수 있다.

[거울사상 검토 기록](notes/map-audit.ko.md) · [LaTeX 원고](paper/mirror-maps.tex)

### 고전 주기

[저장소의 기존 기록 §3](../k3-midpoint/mirror-symmetry-problems.ko.md)에는 꼭짓점이 6개와 12개인 한 쌍의 반례가 있다. 이번에는 꼭짓점 수까지 같게 유지하면서 가족 크기를 임의로 키웠다. 한 가족 안에서는 높이가 $+1$과 $-1$인 층의 곱이 같아 모든 주기가 일치한다. 반면 평행한 꼭짓점 연결선의 최대 길이 비를 읽으면 서로 다른 이진 선택이 복원된다. 그림은 [원고 첫 쪽](paper/equal-periods.pdf)에 있다. $n$이 달라지면 공통 귀환확률열도 달라질 수 있다.

[보행 검토 기록](notes/walk-audit.ko.md) · [LaTeX 원고](paper/equal-periods.tex)

## 검증과 한계

저장소 루트에서 Bash, Python 3.9 이상, elan을 사용한다.

```sh
cd problems/mirror-periods/lean
bash verify.sh
bash crosscheck.sh
```

Lean 4.35.0과 [고정된 mathlib](lean/lake-manifest.json)을 사용한다. 최초 빌드에는 도구와 의존성 다운로드가 필요하다. [검사기](lean/scripts/kernel_audit.py)는 모든 모듈의 [논리 선언](lean/audit/coverage.tsv)을 비공개 정리까지 포함해 조사한다. [공개 정리](lean/audit/theorems.txt)의 공리와 내보낸 증명 의존 항목을 대조한 뒤 빈 환경에서 커널로 재검사한다. 허용 공리는 `propext`, `Classical.choice`, `Quot.sound` 세 가지다. 이어서 `leanchecker-paranoid`와 `nanoda_bin`으로 같은 내보내기를 확인한다.

[여섯 편의 검증 범위](notes/kernel-coverage.ko.md)에서 원고의 문장과 Lean 명제를 대조할 수 있다. 원고와 초기 검토 기록은 작성 시점의 구현 상태를 설명한다. Bleau–Sheridan의 기하학적 해석에 관한 질문과 기존 기록의 평면 네 쌍 문제는 별도의 과제다.
