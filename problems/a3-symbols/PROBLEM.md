# He–Li–Yang의 A₃ 심벌 차원 추측

Song He, Zhenjie Li, Qinglin Yang의 *Notes on cluster algebras and some all-loop Feynman integrals*에서 제시한 문제다.

- [arXiv:2103.02796v3](https://arxiv.org/pdf/2103.02796v3#page=17)에서는 [식 (2.7)](https://arxiv.org/pdf/2103.02796v3#page=12)의 아홉 글자와 §2.4의 식 (2.19) 뒤(인쇄면 16쪽)에 있는 무번호 추측을 사용한다.
- [JHEP 06 (2021) 119](https://doi.org/10.1007/JHEP06(2021)119)에서는 각각 식 (2.8)과 §2.4의 식 (2.20) 뒤에 해당한다.

## 정확한 대상

독립 변수 $u,v,w$에 대해 다음 아홉 함수의 로그 미분이 생성하는 유리수 벡터 공간을 $V$라 하자.

$$
u,\ v,\ w,\ 1-u,\ 1-v,\ 1-w,\ 1-uw,\ 1-vw,\ 1-u-v+uvw .
$$

첫 글자 공간은 $F=\langle d\log u,d\log v,d\log w\rangle_{\mathbb Q}$이다. 무게 $k$에서 $F\otimes V^{\otimes(k-1)}$의 텐서 중 연속한 임의의 두 자리에 쐐기곱을 적용하면 영이 되는 텐서의 차원을 $d_k$라 한다. 계수는 유리수이고 쐐기곱의 값은 유리함수 미분 형식이다. 곱으로 만들어지는 심벌도 포함한다.

모든 $k\ge 1$에 대해 증명할 식은

$$
d_k=\tfrac32\,4^{k-1}+2\cdot 3^{k-1}-2^{k-2}.
$$

원문이 제시한 첫 여섯 값은 $3,11,40,146,538,2006$이다. 원문의 다음 문장에서 별도로 금지하는 인접 쌍까지 제외하면 $3,8,20,44,88,171$로 시작하는 다른 수열이 나온다.

## 첫 단계

$u=1/(1-Y),\ v=Z/(Z-X),\ w=1-X$로 바꾸자. 역변환은 $X=1-w,\ Y=1-1/u,\ Z=vX/(v-1)$이다. 위의 아홉 함수는 차례대로

$$
\frac{1}{1-Y},\quad \frac{Z}{Z-X},\quad 1-X,\quad
\frac{-Y}{1-Y},\quad\frac{-X}{Z-X},\quad X,\quad
\frac{X-Y}{1-Y},\quad\frac{X(Z-1)}{Z-X},\quad
\frac{X(Y-Z)}{(1-Y)(Z-X)}
$$

가 된다. 따라서 $0,1,X,Y,Z$에서 상수 쌍 $01$을 뺀 아홉 쌍의 $\omega_{ij}=d\log(i-j)$가 $V$를 생성한다. 실제로 위의 인수들을 역으로 분리할 수 있고, 각 초평면에서 유수는 해당 성분만 골라내므로 독립이다.

새 기저에서 $F=\langle\omega_{1X},\omega_{1Y},\omega_{0Z}-\omega_{XZ}\rangle$이다. 쌍대 기저를 $t_{ij}$라 하면 첫 자리 제한의 소멸자는

$$
t_{0X},\quad t_{0Y},\quad t_{1Z},\quad t_{XY},\quad t_{YZ},\quad t_{0Z}+t_{XZ}
$$

로 생성된다. 이 여섯 원소가 첫 자리에만 작용하므로 쌍대 대수에서는 오른쪽 아이디얼을 취한다. 이 방향을 지켜야 뒤쪽 자리에서는 아홉 글자를 모두 허용할 수 있다.
