# 공약수가 있어도 칼라비–야우 몫의 지수는 얼마나 빨리 커지는가

**Model ID:** GPT-6 (exact ID unavailable)

2026-12-31 UTC · D038 · [논문 초고](../paper/index.pdf) · [LaTeX](../paper/index.tex) · [Lean](../lean/MirrorPeriods/Index)

**핵심 결론.** Esser–Totaro–Wang의 순환군 몫에서 실제 지수를 $I_n$, 군의 위수를 $m'_n$이라고 하자. 둘은 달라질 수 있다. 그래도 실베스터 수열 $s_n$에 대해

$$
\lim_{n\to\infty}\frac{\log I_n}{\log(s_n-1)}=2
$$

이다. 원고 3절에서 기하학을 전치된 지수행렬의 전하 문제로 옮긴다. Lean은 이 전하의 위수, 네 차원의 반례와 위 극한을 포함한 산술을 검증한다. 7절의 정량적 오차 한계는 별도의 지면 증명이다.

**선행 반례.** 추측 7.4의 159차원 반례는 이미 Jihao Liu가 발표했고 Esser–Totaro가 [arXiv v4의 Comments](https://arxiv.org/abs/2308.08034v4)에 인정했다. [기존 Lean 자료](https://github.com/kyleglsn22-spec/open-problems-lab/blob/fe9f14889fbc6274c1eddd67692e3d750474b152/Lab/EsserTotaro/Main.lean#L300-L311)도 있다. 이 부분은 재검증이다. 아래 추가 차원·지수 공식에 대해서도 우선권을 주장하지 않는다. 선행 자료의 접근 범위와 식별자는 맨 아래에 정리했다.

## 대상과 범위

Esser–Totaro–Wang [ETW]의 추측 7.10(PDF 29)은 특정 klt 칼라비–야우 몫의 지수가 명시한 수 $m$이라는 주장과 각 차원의 최대 지수에 관한 주장을 함께 담고 있다. Esser–Totaro [ET] §7은 같은 예에 대해 기호 $m'_n$을 쓰고, [ET] 명제 7.3(PDF 24–25)에서 지정된 몫의 지수가 $m'_n$일 필요충분조건을

$$
\gcd(m'_n,E_n)=1
$$

로 정리했다. [ET] 추측 7.4(PDF 25)는 이 등식이 모든 정수 $n\ge2$에서 성립한다고 예측하며 $n\le30$의 계산을 언급한다.

**판정.** $n=159$에서는 두 수 모두 $53$의 배수이다. $n=254$에서는 모두 $499$의 배수이다. 따라서 두 홀짝 경우에서 각각 [ET] 추측 7.4와 [ETW] 추측 7.10의 지정된 몫에 관한 지수 공식이 성립하지 않는다. 다른 몫이나 다양체가 $m'_n$을 달성하는지, 각 차원의 진정한 최대 지수가 얼마인지는 이 반례로 결정되지 않는다. [ET] 정리 7.1의 군의 위수와 몫의 지수를 구별해야 한다. 이 예는 [ET] §§3–6의 작은 최소 로그 불일치(mld) 구성과도 다르다.

## 정의를 정수 점화식으로 바꾸기

$n=2r+1$ 또는 $2r$이고 $r\ge1$이다. 홀수 차원에는 $e=1$, 짝수 차원에는 $e=2$를 둔다. 실베스터 수열을 $s_0=2$, $s_{j+1}=s_j(s_j-1)+1$로 둔다. [ET] PDF 7, 19에서

$$
B(a_1,\ldots,a_k)=
\sum_{\ell=0}^k(-1)^{k-\ell}\prod_{\nu=1}^{\ell} a_\nu
$$

로 쓴다. $B(\varnothing)=1$이고 [ET]의 $B_{i_1,\ldots,i_k}$는 이 식에 $(b_{i_1},\ldots,b_{i_k})$를 넣은 것이다. 처음에는 목록 $A$를 비우고 $j=r,r-1,\ldots,e$ 순으로

$$
x=s_j=b_j,\qquad y=1+(x-1)^2 B(A)=b_{2r+1-j},\qquad A\gets(A,y,x)
$$

를 적용한다. 따라서 마지막 목록은 $(b_{r+1},b_r,b_{r+2},b_{r-1},\ldots,b_{2r+1-e},b_e)$이다. $r=1,e=2$이면 목록은 비어 있다. [ET]의 큰 지수 예에서는 이 목록 바깥의 $b'_n$을 **별도로** 정한다.

목록의 곱, 정방향 교대합, 역방향 교대합을 각각 $P=\prod A$, $t=B(A)$, $g=B(\operatorname{rev} A)$라 하자. 시작은 $(1,1,1)$이다. 교대합 끝에 두 항을 붙이거나 앞에 두 항을 추가하면

$$
B(A,y,x)=B(A)+P y(x-1),\qquad
B(x,y,\operatorname{rev}A)=xy B(\operatorname{rev}A)-x+1 .
$$

따라서 $j$를 한 칸씩 낮추며 진행하는 정수 점화식은 다음과 같다. **우변은 모두 갱신 전 값**을 쓴다.

$$
\begin{aligned}
x&=s_j,\qquad y=1+(x-1)^2 t,\\
P_{\rm new}&=P x y,\\
t_{\rm new}&=t+P y(x-1),\\
g_{\rm new}&=xyg-(x-1).
\end{aligned}
$$

유도한 첫 항등식에는 $B(A)$의 마지막 두 항을 새로 더하는 일만 필요하다. 둘째 항등식의 부호는 $A$의 길이가 짝수라는 조건에서 나온다. [ET] PDF 9의 식 $g_k=b_k b_{2r+1-k}g_{k+1}-(b_k-1)$ 및 $t_k-t_{k+1}=(s_k-1)b_{k+1}\cdots b_{2r+1-k}$와도 일치한다. 음수 정수나 자연수 뺄셈이 곤란할 때는 $z_j=s_j-1$로 두고 $z_0=1$, $z_{j+1}=z_j(z_j+1)$과 $g_{\rm new}=xyg-z_j$를 사용한다. 자연수로도 $y\ge1$, $g\ge1$에서 $xyg\ge x$이므로 뺄셈이 정확하다. 유한환 안에서는 보통의 환 뺄셈을 쓴다.

[ET] PDF 19의 (7.1), (7.2)를 위 목록으로 다시 쓰면 다음 표를 얻는다.

| 차원 | $E_n$ | $b'_n$ | $m'_n$ | $u'_n$ |
|---|---|---|---|---|
| $2r+1$ | $(P+1)/2$ | $E_n+t$ | $2b'_n g-1$ | $P+2t$ |
| $2r$ | $(8P+1)/3$ | $E_n+4t$ | $3b'_n g-2$ | $2P+3t$ |

목록에 있는 $x=s_j$는 $j\ge1$이어서 홀수이고 $y$도 홀수이다. 짝수 차원에서는 $j\ge2$이므로 $s_j\equiv 1\pmod3$이고 $y\equiv 1\pmod3$이다. 특히 표의 분수는 두 경우 모두 정수이다. $g$는 홀수인 항이 홀수 개인 교대합이므로 홀수이다.

[ETW] PDF 27 정의 7.4의 대괄호는 갱신 전의 $t$를 펼친 식이고 정의 7.5의 $d$는 홀수에서 $P+2t$, 짝수에서 $4P+6t$이다. 정의 7.6의 마지막 $b_n$은 각각 $(d+1)/2$, $(2d+1)/3$이므로 실제로 위의 $b'_n$이다. PDF 28 정의 7.9의 교대합을 뒷부분 $g$로 묶으면 첫 경우 $2b'_n g-1$, 둘째 경우 $3b'_n g-2$가 된다. 원래의 $m$을 [ET]의 $m'_n$으로 바꿔도 수치가 달라지지 않는다. 기하학에서 초곡면과 그 군은 [ET] 정리 7.1의 정의와 결론을 사용한다. [ETW] PDF 28 정의 7.7에 짝수 차원의 가중치 첨자 범위가 겹쳐 보이는 문제를 독립적인 계산 가정으로 사용하지 않는다.

## 홀수와 짝수 차원의 유한 반례

표의 열은 모두 법 $p$에서의 최소 비음수 잉여이다. $n=159$는 79회, $n=254$는 126회 갱신한다. 논문의 표 1에서는 나눗셈 전의 $P,t,g$를 $2p$ 또는 $3p$로 먼저 줄인다. 여기서는 이 세 열까지 $p$로 한 번 더 줄여 적었다.

| $n$ | $p$ | $r$ | $P$ | $t$ | $g$ | $E_n$ | $b'_n$ | $m'_n$ |
|---|---|---|---|---|---|---|---|---|
| 159 | 53 | 79 | 52 | 34 | 46 | 0 | 34 | 0 |
| 254 | 499 | 127 | 187 | 254 | 37 | 0 | 18 | 0 |
| 764 | 151 | 382 | 132 | 61 | 59 | 0 | 93 | 0 |
| 892 | 523 | 446 | 196 | 235 | 398 | 0 | 417 | 0 |

$159$의 경우 $P+1\equiv53\equiv0\pmod {53}$, $2b'_n g-1\equiv2\cdot34\cdot46-1=3127=59\cdot53\pmod {53}$이다. $254$에서는 $8P+1\equiv1497=3\cdot499$, $3b'_n g-2\equiv3\cdot18\cdot37-2=1996=4\cdot499$이다. 두 법에서 각각 2와 3은 가역이다. 이것만으로 약수 존재를 보였고, 소수성 자체는 이 결론에 필요하지 않다. 법 $p^2$에서의 재계산 결과 $(E_n,m'_n)$은 위 순서대로 $(2544,159)$, $(129740,11976)$, $(9362,6946)$, $(166837,24058)$이다. 전체 최대공약수가 해당 $p$인지는 이 소수 하나의 정보로 정하지 않는다.

### 첫 반례의 짧은 검산표

법 53에서 $s_j$는 $2,3$ 다음부터 $(7,43,5,21,50,13,51)$의 반복이다. $51\cdot50+1\equiv7$이므로 이 반복은 귀납적으로 성립한다. $j=79$부터 $1$까지의 순서는 $(7,51,13,50,21,5,43)$을 11회 반복하고 $7,3$을 덧붙인 것이다.

| 수행 단계 수 | 마지막 $j$ | $P$ | $t$ | $g$ |
|---|---|---|---|---|
| 0 | — | 1 | 1 | 1 |
| 1 | 79 | 47 | 11 | 41 |
| 2 | 78 | 34 | 9 | 18 |
| 3 | 77 | 26 | 33 | 8 |
| 4 | 76 | 25 | 31 | 28 |
| 5 | 75 | 5 | 8 | 28 |
| 19 | 61 | 18 | 50 | 47 |
| 39 | 41 | 39 | 12 | 43 |
| 59 | 21 | 27 | 39 | 43 |
| 77 | 3 | 34 | 35 | 24 |
| 78 | 2 | 32 | 17 | 1 |
| 79 | 1 | 52 | 34 | 46 |

두 독립 구현은 식을 다르게 계산한다. 일차 시간의 갱신식은 계산에 충분하다. 직접 검산에서는 매 단계의 $b$ 목록을 만들고, 맨 앞부터의 곱을 순차 갱신하면서 부호를 교대시켜 $B$를 정의 그대로 구한다. 뒤집은 목록의 $B$도 독립 계산한다. 이 직접 검산은 법 $p,p^2$에서 위 네 행 모두 갱신식과 일치한다. 이 보조 계산은 탐색 단계의 대조용이다. 배포한 [Lean 검산](../lean/MirrorPeriods/Index/Counterexamples.lean)은 법 $p$에 필요한 네 공약수만 인증한다. 처음 세 차원의 $m'_2=19,m'_3=493,m'_4=1201495$도 [ET] PDF 2의 수치와 맞는다.

## 더 정확한 기하학적 지수 공식

[ET] 정리 7.1과 [ETW] §7의 자동사상군 계산을 사용하면 다음과 같이 일반화할 수 있다.

$$
\boxed{\operatorname{ind}(V'/\mu_{m'_n})=
\frac{m'_n}{\gcd(m'_n,E_n)}.}
$$

### 1. 몫의 지수와 체적 형식의 문자

$V'$는 [ET] 정리 7.1의 준매끄러운 칼라비–야우 초곡면이고, $\mu_{m'}$의 작용은 여차원 1에서 자유롭다. 정규 몫 $Z$와 $V'$에서 여차원 2 이상 집합들을 제거하여 몫 사상을 매끄러운 열린집합 사이의 에탈 사상으로 볼 수 있다. $V'$의 표준 다발을 자명화하는 형식 $\omega$에 대한 군의 문자를 $\chi$라 하자. 양의 정수 $k$에서 $\omega^{\otimes k}$가 하강할 조건은 $\chi^k=1$이다. 하강하면 그 형식은 여차원 1에서 영점과 극점이 없으므로 $kK_Z\sim0$이다. 역으로 $kK_Z\sim0$이면 자명화 형식을 올려서 영이 아닌 불변 단면을 얻는다. 정규성과 사영성으로 이런 단면은 $\omega^{\otimes k}$의 상수배이다. 따라서 지수는 $\chi$의 상의 위수이다.

### 2. 거울 차수와 전체 군의 문자

초곡면의 지수 행렬을 $M$, 그 행렬식의 절댓값을 $\Gamma$, 차수를 $D'$, 거울 차수를 $D^T$라 하자. [ETW] PDF 27 명제 7.3 앞의 논증에 따르면 전체 대각 자동사상군 $\operatorname{Aut}_T$는 위수가 $\Gamma/D'$이고 체적 형식에 자명하게 작용하는 핵은 위수가 $(\Gamma/D^T)/D'$이다. 따라서 체적 형식에 작용하는 **상의 위수**는 $D^T$이다.

이 계산은 $M$이 정하는 유한 대각군의 원소를 $M^{-1}v\bmod\mathbb Z^{n+2}$, $v\in\mathbb Z^{n+2}$로 써도 확인된다. 각 좌표 위상의 곱으로 주어지는 행렬식 문자는 $\exp(2\pi i\,\mathbf1^{\mathsf T} M^{-1}v)$이다. 그 상의 위수는 $q=M^{-\mathsf T}\mathbf1$의 좌표 분모의 최소공배수이다. 가중 사영 스칼라에 해당하는 부분군에서는 칼라비–야우 조건으로 이 문자가 자명하다. 이 표현은 아래의 짝수 차원에서 분리된 제곱항이 있어도 적용된다.

### 3. 모든 고리 전하의 분모가 같다

$M^{\mathsf T}q=\mathbf1$에서 고리의 각 단항식 $x_i^{\beta_i}x_{\operatorname{next}(i)}$에 대해

$$
q_{\operatorname{prev}(i)} = 1-\beta_i q_i
$$

이다. 따라서 왼쪽의 기약분모는 오른쪽 $q_i$의 기약분모를 나눈다. 고리를 전부 돌면 해당 좌표의 기약분모들이 모두 같다.

마지막 고리 전하는 [ET] PDF 25의 계산에서 홀수 차원은 $E_n/m'$, 짝수 차원은 $E_n/(2m')$이다. 직접 확인하려면 고리 순서로 적은 지수 목록 $(v'_n,A,b'_n,\delta)$를 보자. 여기서 $\delta=2$ 또는 $3$은 홀수 또는 짝수에 대응한다. 전체 고리 길이는 항상 홀수이다. $f_a(u)=1-au$를 두면 $f_{A_1}\circ\cdots\circ f_{A_{\ell}}(u)=Pu+t-P$이다. 마지막 변수 $x_{n+1}$에 해당하는 $q_{n+1}$에서 시작하여 고리를 역순으로 한 번 돌면

$$
q_{n+1}=P\left[1-b'_n\big(1-\delta(1-v'_nq_{n+1})\big)\right]+t-P.
$$

이에 따라

$$
q_{n+1}=\frac{t+P(\delta-1)b'_n}{1+P\delta b'_n v'_n}.
$$

분자는 위 표의 식을 대입하면 $E_n u'_n$이다. 분모는 홀수 길이 고리 블록의 행렬식으로 [ET] 식 (7.5)와 PDF 24에 의해 홀수 차원은 $u'_n m'$, 짝수 차원은 $2u'_n m'$이다. 짝수 차원 전체 행렬식에는 분리된 $x_0^2$가 주는 추가 인자 2가 붙는다.

### 4. 두 홀짝에서의 결론

홀수 차원은 전체 군이 $\mu_{m'}$이고 거울 차수는 $m'/\gcd(E_n,m')$이다. 짝수 차원에서는 $P$가 홀수이므로 $E_n=(8P+1)/3$은 홀수이고 $b'_n=E_n+4t$ 및 $g$가 홀수이므로 $m'=3 b'_n g-2$도 홀수이다. 분리된 변수 $x_0^2$의 거울 전하는 $1/2$이다. 고리의 기약분모가 $2m'/\gcd(E_n,m')$인 짝수이므로 분리된 변수를 포함해도 거울 차수가 바뀌지 않는다. [ET] PDF 24–25에서는 전체 군을 $\mu_2\times\mu_{m'}$로 나타내고 $x_0\mapsto-x_0$가 체적 형식에 충실하게 작용함을 설명한다. 두 인자의 위수가 서로소이므로 $\mu_{m'}$만의 상의 위수는 $D^T/2$이다. 이것으로 지수 공식이 두 경우에서 모두 성립한다.

## 약분 뒤의 성장과 검증 범위

$Z_n=s_n-1$, $m=m'_n$, $h=\gcd(m,E_n)$으로 놓는다. 원고 4절의 두 부등식 $P\le Z_n\le 9P$와 $P^2\le m\le21P^2$는 $\log m=2\log Z_n+O(1)$을 준다. 이제 약분으로 잃는 양 $\log h$만 통제하면 된다.

1. **모든 차원의 하한.** $c=1,8$과 $z=2,6$을 각각 홀수, 짝수 순서로 정한다. $h$는 $cP+1$과 $zgt-1$을 모두 나눈다. 마지막 두 단계를 벗긴 뒤 얻는 곱을 $P_2$, 한 단계만 벗긴 것을 $P_1$이라 하자. 원고 5절에서 교대합을 소거해 $h$의 양의 배수 $J\le K P_1P_2$를 만든다. 두 번의 제곱 성장과 명시적 상수를 넣으면 $m^5\le (C_n I_n)^8$이다. $C_n$은 홀수 차원에서 4, 짝수 차원에서 64다. 두 단계가 없는 경우도 직접 검증했다.
2. **임의의 고정 거듭제곱.** 한 단계를 거슬러 갈 때의 나눗셈은 모두 $P$의 약수로 나누는 연산이다. $h$와 이 약수는 서로소이므로 합동식을 유지한다. 변수 $T=zt$ 하나를 쓰면 모든 역방향 상태가 법 $h$에서 일변수 유리함수다. 이들의 단항식을 충분히 많이 택하면 분모를 통일한 다항식들 사이에 정수 선형관계가 생긴다. 이 관계를 원래 정수에 대입한 값은 $h$의 배수이다.
3. **0이 아님을 보이는 단계.** 배수가 0이면 상계를 주지 못한다. 곱 $P_j$와 차 $d_j=P_j-g_j$가 각각 커지면서도 비율 $P_j/d_j$가 커진다는 사실을 함께 쓴다. 원고 8절의 세 거듭제곱을 사전식으로 정렬하면 인접한 두 값의 비가 고정 계수의 절댓값 합을 넘어선다. 계수가 0이 아닌 가장 큰 항이 나머지를 압도한다. 항의 크기까지 비교하면 **모든 자연수 $q$에 대해 충분히 큰 $n$에서 $h^q\le Z_n$** 이다. 여기서 $n$의 문턱은 $q$에 따라 달라진다.
4. **극한과 더 강한 추정.** 세 번째 단계로 $\log h/\log Z_n\to0$이므로 $\log I_n/\log Z_n\to2$이다. 원고 7절에서는 이진 지수를 여러 위치에 쓰고, 계수의 크기도 비둘기집 원리로 제어해 $\log h=O((\log m)^{7/8})$을 얻는다. 이 추정은 $h$가 유계이거나 $I_n/m$이 1로 간다는 주장을 포함하지 않는다.

| 확인할 위험 | 검증한 내용 |
|---|---|
| 교대합 방향, 빈 목록, 정수 나눗셈의 순서 | [Word](../lean/MirrorPeriods/Index/Word.lean), [Formulas](../lean/MirrorPeriods/Index/Formulas.lean), [Machine](../lean/MirrorPeriods/Index/Machine.lean)에서 원식과 갱신식, 나눗셈을 포함한 축약 계산을 대조했다. |
| 문자 전체와 부분군의 혼동 | [Loop](../lean/MirrorPeriods/Index/Loop.lean)와 [Charges](../lean/MirrorPeriods/Index/Charges.lean)가 고리의 고정점과 `quotient_order`를 보인다. 짝수 차원에서는 전하 전체를 두 배 하여 위수 2인 인자를 없앤다. |
| 문자의 위수와 기하학적 지수의 동일시 | 초곡면에 관한 [ET] 정리 7.1을 쓰고, 여차원 1에서 에탈인 몫 위의 체적 형식이 언제 내려가는지를 원고 3절에서 증명한다. 이 기하학적 대응은 Lean 밖에 있다. |
| 공약수의 존재와 정확한 크기의 혼동 | [Counterexamples](../lean/MirrorPeriods/Index/Counterexamples.lean)의 각 약수와 `four_losses`는 손실의 하한을 준다. [Growth](../lean/MirrorPeriods/Index/Growth.lean)는 차원 전체의 상한을 준다. |
| 선형관계가 자명해질 가능성 | [Relation](../lean/MirrorPeriods/Index/Relation.lean), [Orbit](../lean/MirrorPeriods/Index/Orbit.lean), [Dominance](../lean/MirrorPeriods/Index/Dominance.lean), [Winner](../lean/MirrorPeriods/Index/Winner.lean)에서 다항식의 관계, 분모 제거, 수치 분리와 비소멸을 각각 확인한다. |
| 극한의 양화사와 홀짝 | [Subpower](../lean/MirrorPeriods/Index/Subpower.lean)가 두 문턱의 최댓값을 취한다. [Quadratic](../lean/MirrorPeriods/Index/Quadratic.lean)과 [IndexLimit](../lean/MirrorPeriods/Index/IndexLimit.lean)의 `index_log_limit`는 실수 로그와 무한대에서의 극한을 사용한다. |

[검사 기록](https://github.com/nogongpal-pixel/Mathematical-Research/blob/306ceda26ed8ac387427ef806517c9c35151c1de/problems/mirror-periods/lean/audit/status.txt)에서 이 원고를 포함한 프로젝트의 공개 정리 선언 1,337개를 검사했다. 자동 생성된 정리를 포함한다. 빈 환경의 Lean 커널과 두 별도 검사기에서 재생했다. 압축 전 내보내기 SHA-256은 `fb94ee09be3fa6e6aad450a5176188811fc448dfef1a3a6d0166f03ce91f246a`이다. 독립 학술 심사는 받지 않았다.

## 문헌과 범위

- [ETW] Louis Esser, Burt Totaro, Chengxi Wang, [Calabi-Yau varieties of large index](https://arxiv.org/pdf/2209.04597v2), PDF 27–29. SHA-256 `874e7a5f62c6f6a1755a33648081ab50e414cedfb0477bddd469bb47c887cfec`.
- [ET] Louis Esser, Burt Totaro, [Log canonical pairs with conjecturally minimal volume](https://arxiv.org/pdf/2308.08034v4), PDF 2, 7–9, 18–25. SHA-256 `64a404cbdb6eb92530c2ce300427075a85b47aca2d4d05837648d66bb87c8a30`.

현재 서술은 해당 판본의 추측을 정확히 대조하기 위한 노트이다. 기존 문헌에 같은 결과가 없다는 주장이나 우선권 주장을 포함하지 않는다.

### 판본과 후속 문헌 점검

- [ETW] 출판본 [Algebraic Geometry 13 (2026), 639–666, DOI 10.14231/AG-2026-019](https://doi.org/10.14231/ag-2026-019)도 직접 대조했다. [출판본 PDF](https://api.algebraicgeometry.nl/Article/21739/2026-5-019.pdf) 23–25, 인쇄 쪽 661–663에서 명제 7.3, 정의 7.4–7.6과 7.9, 추측 7.10 및 30차원까지 계산했다는 문구가 확인된다. SHA-256 `d8ec07381a3c79abaa666c2610a9b53886b8588a4a39042a26afc0f2d47da361`.
- [ET]의 [Totaro 공개본](https://www.math.ucla.edu/~totaro/papers/public_html/lcpair.pdf)도 PDF 25–26의 명제 7.3과 추측 7.4를 대조했다. SHA-256 `4b06d481783dce74ea2099d62bb267e0e4b4d9be283d638695aec976333cfb9e`. [출판본](https://doi.org/10.1007/s00229-024-01588-6)은 manuscripta mathematica 175 (2024), 865–895이다. 출판사에서는 초록과 서지정보만 공개되어 있어 이 판본의 명제 번호는 확인하지 않았다.
- [Totaro 논문 목록](https://www.math.ucla.edu/~totaro/papers/public_html/index.html)에 있는 두 논문 항목, Crossref·zbMATH의 제목 검색, OpenCitations의 두 저널 DOI 인용 정보를 검토했다. OpenCitations에서 [ET]를 인용하는 논문 한 편은 [On explicit bounds of Fano threefolds](https://doi.org/10.1515/crelle-2025-0056)로 나왔다. 이 인용 정보에는 데이터베이스 미수록과 색인 지연이 있을 수 있다.
- arXiv 메타데이터의 네 질의 `mldcalabi` 13건, `etwindex` 13건, `etwprecision` 16건, `etwvolume` 10건을 검토했다. 질의 간 중복이 있다. Singh의 [2502.07031v2](https://arxiv.org/pdf/2502.07031v2) PDF 1–3 정리 0.1은 매끄러운 다양체의 별도 지수 $(s_{n-1}-1)(2s_{n-1}-3)$를 실현한다. 추측 7.10의 klt 몫에 대한 반례와 양립한다.

### 선행 반례 및 기존 형식화

1. **원저자 확인.** [Esser–Totaro v4 초록란의 Comments](https://arxiv.org/abs/2308.08034v4)는 2026-05-22에 v4가 제출되었고, 출판한 본문은 그대로 두되 Jihao Liu의 반례로 추측 7.4가 기각되었음을 명시한다. 명시된 차원은 159이고 예상보다 작은 지수를 가진다고 설명한다. 같은 문구는 [DataCite 메타데이터](https://api.datacite.org/dois/10.48550/arxiv.2308.08034)의 descriptions 중 Other에도 남아 있다. 따라서 원저자의 판정은 PDF 본문만 읽어서는 확인할 수 없다.
2. **원노트와 인용.** 원저자가 링크한 [Jihao Liu의 공개 PDF](https://jihaoliu.org/notes/ET74.pdf)는 여기서 HTTP 403, [웹 아카이브에 수집된 사본](https://web.archive.org/web/20261013120736/https://jihaoliu.org/notes/ET74.pdf)은 429로 반환됐다. [아카이브의 수집 기록](https://archive.org/wayback/available?url=jihaoliu.org/notes/ET74.pdf)은 조회했다. 이 노트에 대한 쪽 번호를 확인한 것으로 취급할 수 없다. Haidong Liu의 [On Fano indices of weighted projective spaces](https://arxiv.org/pdf/2608.03434v3#page=3), arXiv:2608.03434v3, PDF 3의 추측 1.5 직후와 PDF 14의 참고문헌 [9]에서 바로 [ETW] 추측 7.10과 159차원의 실패를 언급한다. 이 논문은 별도의 상계가 살아 있을 수 있음을 덧붙인다. SHA-256 `990cbe77ccd25e66cc646b89ea37b673edd2161af89fa248ffbb08a1ea933191`.
3. **기존 공개 Lean 코드.** [2026-11-30자 공개 커밋](https://github.com/kyleglsn22-spec/open-problems-lab/commit/ba2c39f6e804a8eff6e60588d1f7b5c72759fc1b)과 [같은 프로젝트의 고정본 연구 기록 19–27행](https://github.com/kyleglsn22-spec/open-problems-lab/blob/fe9f14889fbc6274c1eddd67692e3d750474b152/ledger/esser-totaro-conj74.md#L19-L27)을 확인했다. 이 기록은 노트의 제목을 *On a conjecture of Esser, Totaro, and Wang*, 날짜를 2026-05-21로 제시하고 Construction A.1과 Appendix B를 지목하며 $n=159$, $p=53$ 및 $(t,g)\equiv(34,46)$을 밝힌다. 날짜와 부록 번호는 이 2차 자료에 따른다. [공개 소스 79–81행](https://github.com/kyleglsn22-spec/open-problems-lab/blob/fe9f14889fbc6274c1eddd67692e3d750474b152/Lab/EsserTotaro/Main.lean#L79-L81)에서 홀수 차원의 추측만 정의하고 [300–311행](https://github.com/kyleglsn22-spec/open-problems-lab/blob/fe9f14889fbc6274c1eddd67692e3d750474b152/Lab/EsserTotaro/Main.lean#L300-L311)에서 159차원의 공약수 53을 보인다. 이 노트는 해당 외부 소스를 빌드하지 않고 문제 범위와 정리문만 대조했다.

### 성장에 대한 기존 경계와 추가 인용 점검

[ET] [PDF 26–28 보조정리 8.2](https://arxiv.org/pdf/2308.08034v4#page=27)의 좌변은 **예상 지수** $m'_n$이다. 상수 $\alpha$는 PDF 26에서 정의한다. 짝수에서는 $9\alpha/8$, 홀수에서는 $6\alpha^2/7$을 $c_n$으로 놓으면
$$
m'_n\ \ge\ (s_n-1)(2s_n-3)/c_n .
$$
실제 몫의 지수 $I_n$에 이 경계를 옮기려면 $h_n=\gcd(m'_n,E_n)$의 상계를 별도로 입증해야 한다. [ETW]의 종말 특이점 예 및 [Singh](https://arxiv.org/pdf/2502.07031v2#page=1)의 매끄러운 예가 보여 주는 $(s_{n-1}-1)(2s_{n-1}-3)$의 성장은 이미 이중 지수적이다. $s_n-1=s_{n-1}(s_{n-1}-1)$이므로 이들 값은 $s_n$과 같은 차수이다. 실제 §7 몫에 대한 $I_n\gg(s_n-1)^{5/4}$와는 지수와 적용 대상 모두 다르다.

2026-12-30 UTC에 [ETW 인용 19건](https://api.openalex.org/works?filter=cites:W4295694165)과 [ET 인용 5건](https://api.openalex.org/works?filter=cites:W4401703554)의 공통 3건을 합쳐 21건을 확인했다. ET와 ETW가 서로를 인용해서 둘 다 포함된다. 이들 두 논문 및 위의 Haidong Liu를 뺀 나머지 18건의 인용 문맥을 아래에 기록했다. 쪽 번호는 연결한 PDF 기준이다. 인용 색인은 저널과 프리프린트 버전을 합치기도 하므로 해당 아카이브 버전의 본문과 저자 주석을 사용했다.

| 자료 | 관련 쪽 | 인용 맥락 |
|---|---|---|
| [2209.13122v2](https://arxiv.org/pdf/2209.13122v2#page=29) | 29–30 | [ETW] 명제 6.1의 표면 |
| [2211.09187v2](https://arxiv.org/pdf/2211.09187v2#page=2) | 2, 55 | klt 칼라비–야우의 지수가 이중 지수적으로 성장하는 예가 있다는 개괄 |
| [2301.07872v4](https://arxiv.org/pdf/2301.07872v4#page=1) | 1, 23 | 가중 사영 초곡면의 극값 문제와 자동사상 |
| [2304.13823v2](https://arxiv.org/pdf/2304.13823v2#page=11) | 11, 18–20 | 추측 7.10 및 작은 mld 예와의 비교 |
| [2305.19248v1](https://arxiv.org/pdf/2305.19248v1#page=3) | 3–4, 30 | klt 칼라비–야우 표면의 특이점 |
| [2308.06563v1](https://arxiv.org/pdf/2308.06563v1#page=7) | 7, 12 | 표준 계수 쌍에 관한 [ETW] §3의 예 |
| [2308.12958v1](https://arxiv.org/pdf/2308.12958v1#page=14) | 14, 31 | [ETW] 명제 2.2의 곡면과 군 작용 |
| [2308.14268v2](https://arxiv.org/pdf/2308.14268v2#page=11) | 11, 24 | 최소 부피에 관한 [ET] 예 |
| [2311.06732v1](https://arxiv.org/pdf/2311.06732v1#page=25) | 4, 25, 47 | 표준 계수 표면 쌍의 최대 지수 66 |
| [2312.16077v3](https://arxiv.org/pdf/2312.16077v3#page=2) | 2, 7–8 | 표준 계수 쌍과 종말 특이점의 지수 집합 사이 포함 관계 |
| [2406.03570v1](https://arxiv.org/pdf/2406.03570v1#page=2) | 2, 27 | 파노 다양체, 작은 mld와 극값 문제 |
| [2502.07031v2](https://arxiv.org/pdf/2502.07031v2#page=1) | 1–4 | 매끄러운 예의 지수와 베티 수 |
| [2511.16562v5](https://arxiv.org/pdf/2511.16562v5#page=26) | 2, 26–27 | [ETW] §5의 오비폴드 코호몰로지 |
| [2605.05641v2](https://arxiv.org/pdf/2605.05641v2#page=2) | 2, 44 | 극단적인 부피의 초곡면 예 |
| [Singh의 2026년 학위논문](https://escholarship.org/content/qt2jm355sg/qt2jm355sg.pdf#page=40) | 40–46, 130 | 제2장의 매끄러운 예 및 예상 최댓값 |
| [2611.36363v2](https://arxiv.org/pdf/2611.36363v2#page=3) | 3, 12 | 표면의 지수 |
| [2612.26941v1](https://arxiv.org/pdf/2612.26941v1#page=12) | 2, 12, 29 | [ETW] §3의 표준 계수 표면 쌍 |
| [2612.43297v1](https://arxiv.org/pdf/2612.43297v1#page=19) | 3, 19, 22 | [ETW] §5 구성에서 유래한 절대 복잡도 예 |

이 범위에서 $n=254,764,892$의 공약수 499, 151, 523이나 $I_n\gg(s_n-1)^{5/4}$를 입증한 선행 결과를 확인하지 못했다. Jihao Liu의 노트 본문에 159 이외의 사례나 추가 경계가 있는지, 인용 색인 밖에 이 결과가 있는지는 판단을 보류한다. Semantic Scholar는 HTTP 429로 이 시점에 조회하지 못했다. 따라서 이 결론은 **접근한 출처에서의 확인 결과**로 한정한다.
