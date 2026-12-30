# 중점 주변에서 면적 오차를 두 방향의 차로 쓰기

**검증 범위**  
이 노트는 V2 원고 3–6절의 푸리에 추정을 줄이기 위한 별도 수학적 논증이다. 아래에서 $J$의 형태와 정칙 부분의 존재, 비교 중점값 $G(h)$는 Lean에서 증명했다. 이 노트의 이동한 테일러 식과 균일 나머지 추정은 Lean 검증 범위 밖이다. [CheckShift.py](CheckShift.py)는 유한한 다항식 계수와 원점값만 유리수 기호 계산으로 검산한다. 이 노트는 실제 비교 셀의 모양이나 두 번째 흐름을 구성하지 않는다.

## 1. 비교 함수와 상수

V3 보고서의 $z=u+iv$, $f=J=-z^2\operatorname{Log}(z)/\pi+z^2/(2\pi)$, $f(0)=0$을 쓴다. $f'(z)=-(2/\pi)z\operatorname{Log} z$이고 $f'(0)=0$이다. $h>0$일 때

$$
\begin{aligned}
T(u,v)&=\operatorname{Re}\left(f(z+h)-h f'(z+h)
  +\frac{3h^2}{8}f''(z+h)-\frac{h^2u}{24}f'''(z+h)\right),\\
P(u,v)&=\operatorname{Im}\left(f(z)-\frac{h^2}8 f''(z)-\frac{h^2u}{24}f'''(z)\right)
\quad(u>0).
\end{aligned}
$$

$T$는 $u=0$에서도 매끄럽다. 직접 대입하면

$$
 T(0,0)=\frac{h^2}{4\pi}(\log h-1),\qquad
 \kappa_h=\frac{h^2}{4\pi}\left(\frac32-\log 4\right),\qquad
 T(0,0)+\kappa_h=G(h).
$$

따라서 작은 반원판 안에서 $\operatorname{Re}H+T+\kappa_h$를 쓰면 $W$의 중점값은 정확히 $\mathrm{limitWeight}/2+G(h)$가 된다. $T$가 $v$에 대해 짝함수라는 사실은 실수축에 대한 켤레 대칭에서 따른다.

$r=h+u+|v|$라 하자. $|z+h|\asymp r$이고 $n\ge3$이면 $|f^{(n)}(z+h)|\le C_n r^{2-n}$이다. 따라서 $M=-\partial_{vv}(\operatorname{Re}H+T)$에 대해

$$
 M=\frac{2}{\pi}\log(1/r)+O(1),\qquad
 |\nabla M|\le C/r,\qquad |T_{uv}|\le C.
$$

첫 식은 $f''=-(2/\pi)(\operatorname{Log}z+1)$에서 나온다. 둘째 식의 보정항은 $h/r^2$, $h^2/r^3$, $h^2u/r^4$로 제어된다. 셋째 식에서 $f''$는 허수부만 나타나서 유계다. 이 세 추정은 $r$의 상한을 충분히 작게 택하면 V2의 식 (6)을 준다.

## 2. 잔차의 정확한 항등식

아래첨자 $j$는 $u=jh$를 뜻한다. $P_{-1/2}(v)=\operatorname{Im} f(iv)$로 따로 정하고 $P_{j+1/2}(v)=P((j+1/2)h,v)$를 쓴다. $\omega_0=1/2$이고 $j\ge1$이면 $\omega_j=1$이다. $A_{-1/2}=0$으로 놓고 $j\ge0$에서

$$
 A_{j+1/2}=\frac{T_{j+1}-T_j}{h}-\partial_v P_{j+1/2},
 \qquad B_j=\omega_j h\,\partial_v T_j+P_{j+1/2}-P_{j-1/2}.
$$

인접한 두 $A$의 차에 $B_j$의 미분을 더하면 가운데 $P$ 항들이 상쇄된다. $\partial_vP_{-1/2}=\operatorname{Re} f'(iv)=|v|$이므로 원점에서도

$$
 A_{j+1/2}-A_{j-1/2}+\partial_v B_j=
 \begin{cases}
 (T_{j+1}-2T_j+T_{j-1})/h+h\partial_{vv}T_j & j\ge1,\\
 (T_1-T_0)/h-|v|+(h/2)\partial_{vv}T_0 & j=0.
 \end{cases}
$$

좌변을 한 셀의 $v$ 구간에서 적분하면 인접 행과의 겹침 구간에서 적분한 $A$ 두 개의 차와 같은 행에서의 $B$ 끝점 차가 된다. 행끼리 겹침 구간을 나눠 쓰면 반대편 셀에는 부호만 바뀌어 들어간다.

## 3. 원점 근처까지 균일한 상계

증명할 식은 $u=jh$에서

$$
 |A_{j+1/2}|\le Ch^3/r^2,\qquad |B_j|\le Ch^4/r^2.
$$

우선 $|z|\ge 8h$라 하자. 계산을 위해 $T,P$ 정의에서 각각 실수부, 허수부를 취하기 전의 복소식을 $\mathcal T,\mathcal P$로 쓴다. 아래의 첨자 $[1]$은 계수 $u$를 고정하고 $f^{(n)}$을 $f^{(n+1)}$로 바꾸는 연산이다. $A$를 계산할 때는 $\partial_v P=\operatorname{Re}\mathcal P^{[1]}$, $B$에는 $\partial_v T=-\operatorname{Im}\mathcal T^{[1]}$를 쓴다. $j\ge1$에서 $z$를 중심으로 전개하면

$$
\begin{aligned}
 A_{j+1/2}
 &=\operatorname{Re}\left(-\frac{h^3 u}{24} f^{(5)}(z)\right)+O(h^4/r^3),\\
 B_j&=\operatorname{Im}\left(\frac{h^4}{24}
 (u f^{(5)}(z)-f^{(4)}(z))\right)+O(h^5/r^3).
\end{aligned}
$$

$A$ 식은 $j=0$에도 그대로 성립한다. 경계에서 $B_0$는 $P_{-1/2}$를 따로 대입해야 한다. 이때

$$
 B_0=\operatorname{Im}\left(-\frac{17h^4}{384}f^{(4)}(iv)\right)+O(h^5/r^3).
$$

계수 계산은 [CheckShift.py](CheckShift.py)로 재현된다. 나머지는 모든 전개 구간에서 $|z+th|\ge |z|-2h\ge 3|z|/4$인 점을 이용한다. $A$의 $1/h$가 붙은 항에서는 분자를 $h^4$까지 전개한다. 다섯째 차수의 나머지를 $h$로 나누면 $O(h^4/r^3)$이며, $u$가 붙는 항에서는 $u|f^{(6)}|\le C/r^3$을 쓴다. $B$는 넷째 차수까지 전개하면 같은 방식으로 위의 나머지가 나온다.

이제 $|z|<8h$에서 $z=h\zeta$로 바꾼다. 이때

$$
 f(h\zeta)=h^2\left(f(\zeta)-\frac{\log h}{\pi}\zeta^2\right).
$$

보정에 쓰는 도함수들도 같은 식을 미분하여 얻는다. $A,B$에 차수 2 이하의 다항식을 넣으면 두 식 모두 정확히 0이다. 따라서 $\log h$가 붙은 항은 모두 사라진다. 나머지 식에서 $A$는 $h$배, $B$는 $h^2$배로 축소된다. 축소된 식의 $T$ 인수는 실수부가 1 이상이고 양의 반행의 $P$ 인수는 실수부가 $1/2$ 이상이다. 예외인 $P_{-1/2}$에는 연속인 $f$만 쓰인다. 이로써 고정된 콤팩트 영역에서 유계이고 $r\asymp h$이므로 원하는 두 식이 따른다.

## 4. 절단과 비용 추정

$u^2+v^2$의 매끄러운 함수 $\chi$를 작은 반원판에서 1, 조금 큰 반원판 밖에서 0으로 잡고
$\widetilde W=W+\chi(T+\kappa_h-\operatorname{Re} f)$를 쓴다. 절단하는 고정 원환에서는 $D=T+\kappa_h-\operatorname{Re} f$의 4차까지의 미분이 모두 $O(h^2)$이다. 이는 $f(z+h)-hf'(z+h)$의 일차항 소거와 원환에서의 도함수 상계에 따른다. 경계에서 더 필요한 식은

$$
 \partial_u D(0,v)=-\frac{h^2}6\operatorname{Re} f'''(iv)+O(h^3)=O(h^3).
$$

실제로 $f'''(iv)=-2/(\pi iv)$이며 이 원환의 경계에서는 $v\ne0$이다. $\partial_u\chi(0,v)=0$이므로 $\chi D$도 같은 경계 상계를 만족한다. 따라서 2절 우변과 같은 행별 연산을 $\widetilde W$에 적용하면 원환에서 $O(h^3)$의 오차만 남는다. $W$는 조화함수이며 경계에서 $W_u=|v|$와 $W_{uuu}=-\partial_{vv}|v|=0$을 써서 이를 확인한다. 안쪽에서 $\operatorname{Re}H$의 경계 홀수차 미분도 0이다.

$A,B$에 안쪽의 더 작은 반원판에서 1이고 위 원환 안에서 0으로 바뀌는 매끄러운 절단함수를 각각 반행, 정수행에서 곱한다. 전환 구간에서 $A=O(h^3)$이고 $B,\partial_v B=O(h^4)$이다. 마지막 미분 상계는 3절의 전개를 원환에서 한 번 더 미분하면 따른다. 그러므로 절단된 흐름을 뺀 나머지는 행 길이에서 $O(h^3)$이고, 길이가 $O(h)$인 셀 구간을 적분한 뒤에는 $O(h^4)$이다.

**다음 합산에는 비교 셀의 기하 추정을 가정한다.** $r\asymp R$, $R\gtrsim h$, $L=\log(1/R)\ge1$인 띠에서 V2의 행 구간 $J_{ji}$ 길이가 $O(h/L)$이고 셀 수는 $O(R^2L/h^2)$라고 하자. 같은 행에서의 변 가중치는 $\gtrsim L$, 이웃 행과의 겹침 구간 $I$에 대해서는 $\gtrsim |I|/h$라 하자.

- 같은 행의 추가 흐름 $B$는 변당 $O(h^4/R^2)$이므로 셀당 비용이 $O(h^8/(R^4 L))$이다.
- 이웃 행의 추가 흐름은 $\int_I A$이므로 크기가 $O(|I|h^3/R^2)$이다. 비용을 겹침 구간들에 대해 더하면 $\sum_I|I|=O(h/L)$이므로 역시 셀당 $O(h^8/(R^4 L))$이다.

따라서 띠의 비용은 $O(h^6/R^2)$이고 $R$을 $h$에서 고정 반지름까지 두 배씩 늘려 합하면 $O(h^4)$이다. 이 비용은 V2 식 (12)의 기존 흐름과 별도로 합산해야 한다. 특히 이 추가 흐름은 기존의 단일한 변별 상계인 Lean의 **residualRate**에 그대로 대입하지 않는다. 이 노트만으로 **FlowBounds**가 성립하지는 않는다.
