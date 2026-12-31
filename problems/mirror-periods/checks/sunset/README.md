# 선셋 생성함수의 구간 검산

**Model ID:** GPT-6 (exact ID unavailable)

[원고 6–7절](../../paper/sunset-radius.pdf#page=9) · [해설과 수학적 범위](../../notes/sunset-audit.ko.md) · [계산 명세](contract.json) · [부호 전체](run-001/stdout.txt) · [실행 기록](run-001/manifest.json)

## 무엇을 검사하는가

$n=6,10,\ldots,122$와 $r=1,\ldots,n-1$의 1,890쌍을 모두 검사한다. 각 차원에 대해 원고 표 1의 $z=e^{-t}$를 택한다. 식 (29)로 부피에 상한 $\delta=2^{-\kappa}$를 주고 $t_1(t)\le v\le t$이면 식 (24) 우변에 나오는 값을 다음 범위에 가둔다.

$$
z\le e^{-v}\le z/(1-\delta),\qquad
U+t,\ U+v\ \in H(z)+[0,\delta].
$$

해당 구간 **전체**에서 $\partial_v F_r(U,v)$의 추정 구간이 0을 제외하는지 검사한다. 그러면 양 끝의 값이 같을 수 없으므로 해석적 연속에서 특이항이 전부 지워진다는 가정에 모순이다. 출력의 부호는 이 도함수의 부호다. $D_r$ 자체의 부호, 최종적으로 교대하기 시작하는 차수, 전체 복소해석 논증은 이 계산으로 판정하지 않는다.

## 재현

64비트 Linux, Python 3.9 이상, C++17 컴파일러와 GMP 개발 파일을 사용한다. 저장소 루트에서 다음을 실행한다.

```sh
cd problems/mirror-periods/checks/sunset
g++ -std=c++17 -Wall -Wextra -Wpedantic -O3 ambient.cpp -lgmpxx -lgmp -o ambient
python3 -I -S certificate.py > reproduced.tsv
cmp reproduced.tsv run-001/stdout.txt
python3 -I -S ambient-review.py
```

마지막 보조 검사에는 Python 3.10 이상이 필요하다. [정수 계산](certificate.py)은 $2^{1792}$배 한 정수로 양 끝을 유지하며 아래·위 나눗셈을 따로 한다. [C++ 소스](ambient.cpp)의 두 칸 앞 여백은 음의 차수의 계수를 0으로 두기 위한 것이다. 식 (30)에서 $k$는 내림차순, $h$의 차수는 오름차순으로 갱신한다. 아래끝 식에서 이전 차수의 계수를 뺄 때는 그 위끝을 사용한다. $p_m$과 $B_m(h)$의 상수항이 동일하다는 사실로 $H(z)$를 함께 계산한다. $\zeta(j)$는 에타함수의 오일러 변환을 쓴다. 코드의 `M`은 표의 첫 생략 차수 $N$이다.

실행 기록은 Python 3.12.14, GCC 14.2.0, GMP 6.3.0 환경에서 작성했다. 지정한 입력과 출력을 Mathbox 기록 검증기로 대조했으며 상태는 `completed`, 실행 시간은 195.08초였다. 모든 구간에서 0이 제외되었다. 첫 실행과 제한을 두고 재실행한 표가 바이트 단위로 일치했다. SHA-256은 `b5d921bfd2a4c1c2ebbf1d1a98e2b464a10b72f40c7e29938f74f5b05e03c92d`다. 컴파일된 실행 파일은 배포하지 않는다. 다른 도구 사슬에서는 실행 파일의 해시가 달라질 수 있다.

## 오류 점검

다른 Codex 에이전트가 [독립 보조 코드](ambient-review.py)에서 순서 있는 합성들을 직접 열거했다. $n=6$에서 $0\le m<7$, $n=10$에서 $0\le m<5$를 검사해 구간의 양 끝과 중점의 정확한 유리수 값이 모두 계산 구간에 포함됨을 확인했다. 상수 검산의 첫 시도에서는 오일러 상수의 하한 $0.577$을 보이기에 조화수 2,000항의 오차가 컸다. 3,000항을 써서 구간을 좁혔으며 [수정 실행 기록](ambient-review-002/manifest.json)과 [출력](ambient-review-002/stdout.txt)을 남겼다. 본 계산은 이 오일러 상수 근사를 사용하지 않는다. 이 상수는 원고 6절의 해석적 추정에만 쓰인다.

정수 알고리즘, 유한 범위의 축약 및 원문 번역에는 구현·해석 오류 가능성이 남는다. 구간 검산은 Lean 커널 증명과 별개의 증거다. [원문 (11.5)의 Lean 증명](../../lean/MirrorPeriods/Sunset/Potential.lean)은 이 계산에 의존하지 않는다.

## 다른 구현으로 전체 구간 대조

[두 번째 계산](recompute.py)은 위의 정수 프로그램을 불러오지 않는다. 마디마다 다른 정밀도로 Arb의 실수 구간을 쓰고, (30)의 전달식 대신 두 급수의 곱으로 $B_m(h)$를 만든다. 구체적으로

$$
F(s)=\sum_{\ell\ge0}\frac{s^\ell}{(\ell!)^2},\qquad
G(s)=\sum_{\ell\ge0}H_\ell\frac{s^\ell}{(\ell!)^2}
$$

라 두고 $[s^m]F^{n-j}G^j$에 $(m!/n^m)^2(-2)^j/j!$을 곱해 $h^j$의 계수를 구한 뒤 공통인자 $\prod_{\ell\le m}(1+h/\ell)^2$를 곱한다. 이 식은 정한 $j$개 위치에 조화수 인자를 붙인 다음 대칭성을 쓰면 나온다. 부피 상한은 타원체에서 직접 계산하고, 감마함수 역수는 Arb의 급수 연산으로 처리한다. 무한 꼬리는 $3^n$ 대신 $e^n$을 쓰며 비의 상한으로 $ze^\delta(1+1/N)^n(1+\beta/(N+1))^2$를 쓴다.

Python 환경에 `python-flint==0.9.0`이 있으면 아래 방법으로 비교할 수 있다. 확인할 때 FLINT 3.6.0을 사용했다.

```sh
python3 recompute.py > convolution.tsv
cut -f1,5 run-001/stdout.txt | tail -n +2 | cmp - convolution.tsv
```

[별도 명세](recompute.json) · [실행 기록](convolution-001/manifest.json) · [두 번째 부호 전체](convolution-001/stdout.txt)

상태는 `completed`이며 약 551초가 걸렸다. 30개 차원의 1,890개 부호가 모두 일치했다. 첫 번째 실행과 두 번째 실행의 계산 방법은 다르며, 부호 검사로 환원하는 수학적 논증은 공유한다. 두 코드는 같은 AI가 작성했다. 외부 전문가의 독립 검토는 남아 있다.
