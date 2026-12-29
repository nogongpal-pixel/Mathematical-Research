# 가중치와 한 단계 오차의 증명

**Jeongmu Ryu 연구 초안 보충 자료**  

이 문서는 정규화된 극한의 실수 해석과 확률적 계산을 설명한다. 1–4절은 [Approximation](GridLimit.lean)을 얻는 해석학적 방법이다. Lean에서는 같은 명제를 [유한 격자의 세분과 정수 부등식](FoldTheorem.lean)으로 직접 증명했다. 5–7절에서 다루는 [VertexInput](Observable.lean)도 [VertexTheorem.lean](VertexTheorem.lean)에서 증명했다. 커널이 검증한 증명의 경로는 [증명 안내](Proof.ko.md)에서 볼 수 있다. 본문의 실수 계산과 9절의 문헌 논증은 별도의 수학적 해설이다.

$n=4k+1-c$, $c\in\{0,1\}$이다. $W=\lfloor\log_2 k\rfloor+2$, $\ell=\lfloor k/W^2\rfloor$, $T=k-\ell$이다. 모든 로그는 자연로그이며 $\phi(x)=-x\log x$, $\phi(0)=0$이다.

## 1. 유한 격자가 주는 목표

한 변이 $q$인 [허용 격자](GridDefs.lean)에서 칸의 분자를 공통분모 $D_0$로 나눈 값을 $p_{ij}$라 한다. 모든 행과 열의 합이 1이고 두 방향 대각선의 합은 각각 1 이하이다. 두 방향의 대각선에 대해 남은 용량을 $z_{\pm,j}$라 쓴다. 비어 있는 대각선은 $z=1$로 둔다. 다음 수를 정의한다.

$$
F_q=\frac{\sum_{i,j}\phi(p_{ij})+
                  \sum_{\pm,j}\phi(z_{\pm,j})}{q}-\log q-3,\qquad
\lambda_{\rm grid}=\sup \exp F_q .
$$

상한은 모든 양의 정수 $q,D_0$와 허용 격자에 걸쳐 취한다. [GridCuts.lean](GridCuts.lean)의 상한 판정은 이 정의와 일치한다. 실제로 절단 위치 $t=q-1$ 또는 $q$에서 칸과 양쪽 여유분의 분자 총합은 $(4t+2-q)D_0$이다. 따라서 코드의 $\log(\mathrm{massPower}/\mathrm{gridMoment})$는 위 두 엔트로피 합의 $D_0$배다. 비어 있는 대각선을 포함해도 $\phi(1)=0$이다. $b>0$인 모든 정수에 대한 판정에서 $(b+1)\log(1+1/b)>1$이고 그 극한이 1이라는 사실을 쓰면 $\mathrm{Covers}(x,y)$는 $\lambda_{\rm grid}\le x/y$와 동치이다.

$\mathrm{Below}(u,v)$이면 어떤 $x/y>u/v$에서 상한 판정이 실패한다. 그 반례 격자와 해당 $b$에 대해

$$
 F_q>\log(x/y)+3\big((b+1)\log(1+1/b)-1\big)>\log(u/v).
$$

이 엄격한 차이를 이후 근사에 사용한다.

## 2. 격자에서 대칭 밀도 만들기

정사각형 $[-1/2,1/2]^2$를 같은 크기의 $q^2$개 칸으로 나누고 각 칸에 밀도 $q p_{ij}$를 준다. 두 좌표의 주변 밀도는 1이다. 차 또는 합을 취하는 대각선 사영에서 중심이 $j/q$인 칸의 기여는
$p_{ij}(1-q|s-j/q|)_+$ 꼴이다. 여기서 $j$는 해당 대각선 번호이다. 이는 변이 $1/q$인 두 구간의 겹치는 길이를 계산하면 나온다. 따라서 각 사영 밀도 $d_\pm$는 격자점의 대각선 합을 선형 보간한 함수이고 $0\le d_\pm\le1$이다. 간격별 오목성 및 양 끝점의 여유분 1로부터

$$
\int_{-1}^1\phi(1-d_\pm(s))\,ds\ \ge\ q^{-1}\sum_j\phi(z_{\pm,j}).
$$

칸 밀도의 엔트로피는 $q^{-1}\sum\phi(p_{ij})-\log q$이다. 정사각형의 여덟 대칭으로 밀도를 평균하면 제약이 보존되고 오목성에 의해 전체 엔트로피가 감소하지 않는다. 두 사영은 같은 짝함수 $d$가 된다.

공통 세분 위에서 다음 밀도를 작은 양의 유리수 비율 $\epsilon$만큼 섞는다. 이 예는 원고에서 인용한 Simkin의 3×3 구성이다.

$$
\begin{pmatrix}
0.9&1.2&0.9\\
1.2&0.6&1.2\\
0.9&1.2&0.9
\end{pmatrix}
$$

각 행과 열의 합은 3이며, 각 방향의 대각선 합을 3으로 나눈 최댓값은 $0.8$이다. 보간으로 구간 전체에서 같은 상한을 얻는다. 혼합 뒤 $f\ge0.6\epsilon$이고 $d\le1-0.2\epsilon$이다. 유계 구간에서 $\phi$가 균등연속이므로 $\epsilon$을 충분히 작게 택하면

$$
\mathcal H(f)=-3+\int_{[-1/2,1/2]^2}\phi(f)+
        4\int_0^1\phi(1-d(s))\,ds>\log(u/v).
$$

## 3. 정수 가중치와 정규성

격자 경계에서는 인접 칸의 값을 평균한다. 이 규약은 대칭과 각 행의 적분을 보존한다. 유리수인 모든 값을 정수로 만드는 고정 양의 정수 $B_0$를 택한다. $x_i=(i-c/2)/n$으로 놓고, $1\le i<j\le2k$인 간선 $e$에

$$
 D=B_0 n,\qquad w_e=2B_0 f(x_i,x_j),\qquad
 p_e=w_e/D=2 f(x_i,x_j)/n
$$

을 준다. 다른 입력에는 가중치 0을 주고 초기 감시 함수는 항상 거짓으로 둔다. 각 간선의 양의 대각선 번호는 $j-i$와 $i+j-c$다.

부호를 모두 붙인 $x_i$에 홀수 판의 0을 더하면 정확히 $n$개 구간의 중점들이다. 고정된 밀도 $f$의 한 행이나 대각선에서 값이 바뀌는 지점의 개수는 $k$와 무관한 상수로 제한된다. 중점합과 적분의 차이는 경계를 포함한 구간에서만 생겨 $O_f(1/n)$이다.

* 한 행에서 0과 같은 절댓값을 지운 뒤 각 다른 거리 번호가 두 번 나타난다. 따라서 각 거리 번호의 가중치 합은 $1+O_f(1/k)$이다.
* 양의 대각선에서는 좌표가 0이거나 두 절댓값이 같은 점이 최대 세 개다. 이를 지우면 해당 번호를 쓰는 간선마다 두 점씩 남는다. 따라서 $\lambda_j=\sum_{e\ni j}p_e=d(j/n)+O_f(1/k)$가 균일하게 성립한다. 번호 $n$은 비어 있을 수 있고 범위 밖에서는 합이 0이다.
* 정사각형에서는 $O(n)$개 점이 빠지고 간선마다 여덟 점이 남는다. $S=\sum_e p_e$라 하면 행의 결과로 $S=k+O_f(1)$이다. 또 $\sum_e\phi(p_e)=S\log(n/2)+k\int\phi(f)+O_f(1)$이다. 마지막 등식은 $\phi(2f/n)=(2/n)\phi(f)+(2f/n)\log(n/2)$를 합하면 나온다.

따라서 충분히 큰 고정 정수 $H$로 [Balanced](Balanced.lean)의 네 조건을 만족한다. 구체적으로 $1/(Hk)\le p_e\le H/k$, $\lambda_j\le H/(H+1)$이고 거리 번호의 오차는 $H/k$ 이하다. $Hk\le(2k)^3$이므로 [Density](KernelRule.lean)의 하한도 성립한다. $z_j=1-\lambda_j$는 0에서 균일하게 떨어져 있어 $\phi$의 도함수가 이 구간에서 유계다. $d$는 고정된 구간별 일차함수다. 그러므로

$$
 \sum_{j=1}^{4k}\phi(z_j)=4k\int_0^1\phi(1-d(s))\,ds+O_f(1).
$$

## 4. 계승의 비용과 Approximation

$R=kD$라 하고 다음 양을 [WeightEnergy.lean](WeightEnergy.lean)의 정의 그대로 쓴다.

$$
 U=\frac1R\log\frac{\mathrm{floorProduct}^{\sum w_e}(R!)^{4k}}
                         {\mathrm{baseEnergy}\cdot\mathrm{cost}},
 \qquad J=\sum_{i=0}^{T-1}\log(1-i/k).
$$

먼저 [WeightProduct.lean](WeightProduct.lean)에서
$\mathrm{floorProduct}/\mathrm{unit}^T=(1-1/W)^T\exp(2J)/R^T$이고,
$\log\mathrm{initialMoment}=D(S\log D-\sum_e\phi(p_e))$이다.
[WeightFactorial.lean](WeightFactorial.lean)의 $\mathrm{cost}$는 $R^{2\ell DS}\prod_j(Rz_j)!$이다. 각 $Rz_j$는 정수이고

$$
 \log(R!)-\log((Rz_j)!)\ge \int_{Rz_j}^{R}\log x\,dx
   =R\big[(1-z_j)(\log R-1)+\phi(z_j)\big].
$$

한 간선이 서로 다른 두 대각선 번호를 쓰므로 $\sum_j(1-z_j)=2S$다. 위 식을 합하고 분모의 $R^{2\ell DS}$를 빼면 계승 부분의 기여는 적어도 $2S(T/k)\log R-2S+\sum_j\phi(z_j)$이다. 이제 $\log D$ 항을 소거하면

$$
 U\ge\frac Tk\left[S\{\log k+\log(1-1/W)\}+\sum_e\phi(p_e)\right]
       +\frac{2S}kJ-2S+\sum_j\phi(z_j).
$$

감소함수의 왼쪽 합을 쓰면 $J\ge k\int_0^1\log(1-x)\,dx=-k$이다. 마지막 구간을 생략하면 음수 항이 줄어든다. 또 $\log(T!)\le\log(k!)\le k\log k-k+1+\log k$이다. $\ell\log k=o(k)$, $k/W=o(k)$와 3절의 합을 대입하여

$$
 U+k\log2-\log(T!)\ \ge\ k\big[\log n+\mathcal H(f)\big]-o(k).
$$

고정된 양의 정수 $m$에 대해 [priceTarget](GridLower.lean)을 넣은 $\mathrm{EnergyAt}$은 정확히

$$
 k\log(\lfloor un/v\rfloor+1)
 \le U+k\log2-\log(T!)+\frac{\lfloor k/4\rfloor\log2}{8m}
$$

이다. 왼쪽은 $k[\log n+\log(u/v)]+O(1)$이다. 2절의 엄격한 차이가 오차를 흡수한다. 이로써 $\mathrm{Approximation}(c)$에 필요한 가중치 가족을 얻는다.

## 5. VertexInput을 위한 관측량

이제 임의의 고정 양의 정수 $H$와 [Balanced](Balanced.lean)를 만족하는 임의의 가중치를 택한다. 3절의 특수한 형태를 요구하지 않는다. 간선은 거리 번호 두 개와 대각선 번호 두 개를 갖는다. 두 종류의 번호는 서로 다른 꼭짓점으로 취급한다. 거리 번호의 $\lambda_v$는 1로 두고, 대각선 번호의 $\lambda_v$는 해당 $p_e=w_e/D$의 합으로 둔다.

충돌하지 않는 $i$개 간선의 기록을 $P$, 남은 수를 $R=k-i$라 한다. 이 절부터 $R$은 4절의 $kD$와 다른 양이다. $i<T$이면 $k\le RW^2$이다. $k$가 충분히 크면 $R\ge2$이다. 자유 간선은 $P$가 쓴 꼭짓점과 겹치지 않는 간선이다. 다음을 정의한다.

$$
 p_v=1-i\lambda_v/k,\qquad
 W_e=\frac{p_e}{\prod_{v\in e}p_v},\qquad
 Z_*=\sum_{e\ \mathrm{free}}W_e,\qquad
 X_v=\sum_{\substack{e\ \mathrm{free}\\ v\in e}}p_v W_e .
$$

$v$를 처음 덮는 간선이 선택되면 바로 직전의 $X_v$로 고정한다. 길이 $T$에서도 $R>0$이 되도록 $k$를 충분히 크게 택한다. 이렇게 정의한 값은 각 기록과 그 한 단계 연장에 대해 유리수이다. 다음 상수들을 쓴다.

$$
 L=H(H+1)^2,\qquad \rho=64LW^4/k,\qquad
 \delta=\max_v|X_v-\lambda_v|.
$$

정수 $M>0$으로 분모들을 없애 $g_v(P)=M(X_v-\lambda_v)$와 $B=M\rho$를 정수로 만든다. 구체적으로 $C_i$를 [KernelRule.lean](KernelRule.lean)의 $\mathrm{common}(i)$라 할 때
$M=kD\prod_{i=0}^T((k-i)^2 C_i)$를 써도 된다. 실제로 자유 간선의 코드 점수를 $q_e$라 하면

$$
 W_e=\frac{k^4D}{R^2 C_i}q_e,\qquad
 a_i=\frac{k^3DM}{R^2 C_i},\qquad
 a_i Z=M Z_*/k,\quad Z=\sum_e q_e
$$

이고 합은 자유 간선 위에서 취한다. $v$의 점수 합을 $h_v^{\rm raw}$라 하면 거리 번호에서는 $M X_v=a_i R h_v^{\rm raw}$이다. 대각선 번호에서는 $D M X_v=a_i(kD-iD\lambda_v)h_v^{\rm raw}$이다. 위 $M$은 이 식들의 분모를 모두 없애며 $\lambda_v$의 분모도 나눈다. 유효한 기록 밖에서는 $g_v$를 0으로 확장한다.

관측량 목록은 거리 번호 $2k$개와 대각선 번호 $4k$개를 합친 크기 $6k\le(2k+1)^3$이다. 초기에는 대각선의 차이가 0이고, 거리 번호의 차이는 $H/k\le\rho$이다. 따라서 $|g_v([])|\le B$이다.

## 6. 정규화와 꼭짓점별 오차

[OneStep](Observable.lean)이 요구하는 범위는 $8W^{16}\delta\le1$이다. 이 범위에서 $P$가 쓰지 않은 거리 번호는 정확히 $2R$개다. 이들의 $X_v$를 더하면 각 간선이 두 번씩 기여해 $2(R/k)Z_*$가 된다. 따라서 $|Z_*/k-1|\le\delta$이고 $Z_*\ge k/2$이다. 5절의 $a_i$와 $E=M\delta$를 대입하면 [VertexEstimate](Observable.lean)의 정규화 부등식 두 개를 얻는다. 자유 간선의 각 꼭짓점에 대해 $X_v\le\lambda_v+\delta$를 5절의 정수식으로 바꾸면 나머지 네 부등식도 나온다.

다음 하나의 간선을 $W_e/Z_*=q_e/Z$에 비례해 뽑는다. 자유 꼭짓점이 덮일 확률 $h_v$는

$$
 h_v=\frac{X_v}{p_vZ_*},\qquad
 \left|h_v-\frac{\lambda_v}{kp_v}\right|\le\frac{4\delta}{R},
 \qquad h_v\le\frac3R.
$$

여기에는 $p_v\ge R/k$, $\lambda_v\le1$, $|Z_*/k-1|\le\delta\le1/2$를 썼다. 대각선에서는 추가로 $p_v\ge1/(H+1)$이므로 $W_e\le Lk/R^2$이다.

서로 다른 두 꼭짓점을 함께 쓰는 간선은 세 개 이하다. 거리 번호 둘은 간선을 정하고, 서로 다른 대각선 번호 둘은 작은 쪽이 차이, 큰 쪽이 합에서 $c$를 뺀 값이므로 역시 간선을 정한다. 거리 번호 $x$와 대각선 번호 $d$를 고정하면 다른 끝은 $x+d,x-d,d+c-x$ 중 하나다. 따라서 서로 다른 두 꼭짓점이 이번 한 수에서 함께 덮일 확률은 $6L/R^2$ 이하이다.

## 7. 한 수의 평균 변화와 최대 변화

아직 고정되지 않은 $X_v$의 한 항 $p_v W_e$를 본다. $b$는 $v$를 건드리지 않고 $e$의 다른 세 꼭짓점 중 하나 이상을 덮는 확률, $z$는 $e$의 아무 꼭짓점이나 덮는 확률이라 한다. 다른 세 꼭짓점에 대해

$$
 s_u=\lambda_u/(kp_u),\qquad S_e=\sum_{u\in e\setminus\{v\}}s_u,\qquad
 F_e=\prod_{u\in e\setminus\{v\}}(1-s_u)^{-1}.
$$

$v$가 덮이면 항을 고정하고, $b$의 사건에서는 항이 사라지며, 아무도 덮이지 않으면 항이 $F_e$배가 된다. 세 꼭짓점끼리의 교집합 세 개와 $v$와의 교집합 세 개를 빼면 합집합 확률의 하한을 얻는다. 따라서

$$
 |b-S_e|\le12\delta/R+36L/R^2,\qquad z\le12/R.
$$

$0\le s_u\le1/R\le1/2$이므로 곱의 기하급수 전개에서 일차항을 뺀 나머지는 $(1-1/R)^{-3}-1-3/R$ 이하이다. 양의 계수를 사용해 $1/R=1/2$에서 나머지를 평가하면

$$
 0\le F_e-1-S_e\le22/R^2,\qquad 0\le F_e-1\le14/R.
$$

평균 상대 변화는 $-b+(1-z)(F_e-1)$이다. 위 식들로 이 값의 절댓값은 $12\delta/R+226L/R^2$ 이하이다. 여기서 $36L+22+12\cdot14\le226L$을 썼다. 항을 모두 합하면 $X_v\le2$이므로

$$
 |\mathbb E(\Delta X_v\mid P)|\le24\delta/R+452L/R^2 .
$$

$v$가 살아남을 때 사라지는 항은 최대 $4\cdot3=12$개이고, 각 항은 최대 $Lk/R^2$다. 남는 항의 증가분을 모두 더하면 $14X_v/R\le28/R$이다. 따라서

$$
 |\Delta X_v|\le(12Lk+28R)/R^2.
$$

고정된 $X_v$의 두 변화량은 모두 0이다. 마지막 두 식에 각각 $MZR^2$와 $MR^2$를 곱하면 [OneStep](Observable.lean)의 가중 변화 합과 개별 변화의 정수 부등식이 된다. 상수는 $H$와 무관하며 충분히 큰 $k$의 기준은 $H$에 의존해도 된다. 이것으로 $\mathrm{VertexInput}(c)$의 수학적 논증을 마친다.

## 8. Lean이 확인한 연결과 검증 밖의 단계

[FieldScale.lean](FieldScale.lean)과 [FieldConversion.lean](FieldConversion.lean)은 위 상수를 넣어 $d=22$, $C=24$로 [Tracking](GridLimit.lean)이 따라옴을 검증한다. [GridPrecision.lean](GridPrecision.lean)의 `grid_limits`는 두 증명을 결합해 $c=0,1$에서 각각 $\lambda_{\rm grid}$와 $\lambda_{\rm grid}/2$에 대한 모든 유리수 비교를 준다. [Main.lean](Main.lean)의 `quarter_turn_growth`는 두 나머지에 공통인 구간을 제공한다. `numerical_interval`은 7×7 격자로 얻은 하한 $0.13$을 실제 개수의 첫 번째 정규화 수열에, $0.065$를 두 번째에 적용한다.

일반 N-퀸 해의 개수 $Q(n)$와 비교할 때는 [OrdinaryRoots](RootLimit.lean)가 추가로 필요하다. 이는 $Q(n)^{1/n}/n$이 같은 격자 상수로 수렴한다는 별개의 명제이다. Simkin 상수와의 동일시 및 그 수치 근삿값은 여기서 커널로 검증하지 않았다.

## 9. 일반 N-퀸의 상수와 연결하는 추가 논증

원고에 인용된 Michael Simkin의 [The number of n-queens configurations, arXiv:2107.13460v3](https://arxiv.org/abs/2107.13460v3)에서 정리 1.1은 일반 해의 극한을 준다. 유한 격자 상수로 해석하려면 다음 두 방향을 모두 확인해야 한다.

**격자에서 연속 모형으로.** 2절에서 만든 밀도는 좌표 주변분포가 균일하고 양 대각선의 사영 밀도가 1 이하인 계단함수이다. 그러므로 논문의 정의 2.3–2.4를 만족한다. 정의 2.8–2.9에서 두 보완 대각선 분포의 밀도는 $1-d_\pm$이다. 각 분포의 총질량이 1이고 기준 균등밀도가 $1/2$여서 음의 상대 엔트로피는 각각 $\int\phi(1-d_\pm)-\log2$이다. 두 상수항이 $2\log2$와 소거된다. 2절의 보간 부등식으로 $F_q\le\max_\Gamma H_q$를 얻는다. 여기서 논문의 $H_q$는 퀸 배치 엔트로피를 가리키는 기호다.

**연속 모형에서 유리 격자로.** 보조정리 2.22와 정리 2.24에서 전체 공간을 택하면 $\max_\Gamma H_q=-\alpha$이다. 보조정리 3.5를 유한 엔트로피를 가진 최대점에 적용한다. 원하는 만큼 작은 손실로 좌표 주변분포가 균일하고 밀도가 양의 하한을 가지며 두 사영 밀도가 1에서 떨어진 계단함수 $f$를 얻는다.

이 함수의 격자를 정수배로 세분하여 한 변의 칸 수를 $q\to\infty$로 보낸다. 세분한 각 칸의 질량에 $q$를 곱한 값 $p_{ij}$를 쓰면 행과 열의 합은 1이다. 2절의 삼각형 보간식에서 각 대각선 합이 바로 사영 밀도의 격자점 값임을 알 수 있다. 따라서 대각선 제약에 엄격한 여유가 있다. 칸 엔트로피 부분은 매번 정확히 $\int\phi(f)$이고, 대각선 여유분의 합을 $q$로 나눈 값은 연속함수 $\phi(1-d_\pm)$의 리만합이다. 그러므로 이 실수 격자의 $F_q$가 $H_q(f)$로 수렴한다.

충분히 큰 $q$ 하나를 고정한다. 왼쪽 위 $(q-1)\times(q-1)$개 항을 유리수로 근사하고 행과 열의 합이 1이 되도록 마지막 행과 열을 정한다. 마지막 칸은 행으로 계산해도 열로 계산해도 같고, 모든 항의 변화량은 처음 오차의 $q^2$배 이하다. 양의 최솟값과 대각선 여유분이 있으므로 근사를 충분히 정밀하게 하면 제약은 보존된다. 유한합의 연속성으로 엔트로피 손실도 임의로 작게 할 수 있다. 공통분모로 정수화하면 [Admissible](GridDefs.lean)의 격자다. 이에 따라 $\log\lambda_{\rm grid}\ge\max_\Gamma H_q$이다.

두 방향을 합치면 $\lambda_{\rm grid}=e^{-\alpha}$이다. 이는 Simkin의 정리들을 인용한 수학적 추론이며 [grid_comparison](Main.lean)의 세 번째 입력을 설명한다. 논문에서 일반 해의 극한을 증명했다는 사실만으로 회전대칭 해의 두 극한까지 자동으로 증명되지는 않는다.

**출처 확인 범위.** 2026년 12월 29일 UTC에 기존 로컬 PDF의 제목, 저자, 버전 표기(2022년 11월 23일), SHA-256 및 추출문을 대조했다. 해시값은 `f056fa12cf68469b256fe05921eb27558a64766d159e3056f8cea4046c9ee168`이다. 대조 지점은 1, 5–7, 10–11, 16–17쪽의 위 정의와 정리 및 관찰 3.8이다. 유리수 근사와 세분에 의한 격자 극한은 이 문서에서 덧붙인 논증이다. 원문 전체의 증명을 독립적으로 재검증하거나 새 결과의 우선권을 조사한 것은 아니다.
