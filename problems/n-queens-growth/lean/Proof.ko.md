# 90도 회전대칭 N-퀸 성장률의 유한 증명

Jeongmu Ryu · [주정리](Main.lean) · [정리의 해석](README.ko.md) · [검증 로그](verification.txt)

여기서는 Lean 증명에 실제로 쓰인 유한한 계산을 설명한다. 요점은 **하나의 작은 격자에서 출발해, 크기가 충분히 큰 모든 판에 쓸 수 있는 가중치를 만든다**는 것이다. 상한도 같은 격자들의 성질로 얻으므로 두 추정이 같은 값에서 만난다.

## 1. 배치에서 짝짓기로

$n=4k+1-c$로 놓는다. $c=1$이면 짝수 판이고 $c=0$이면 홀수 판이다. 좌표를 중심에서부터 두 배로 재면 중심 이외에 가능한 양의 거리는 $2i-c$로, $1\le i\le2k$이다. 90도씩 돌려 얻은 네 퀸의 묶음은 서로 다른 두 거리 번호 $i,j$를 사용한다. 작은 번호를 먼저 적는다.

이 쌍은 거리 번호 $i,j$와 대각선 번호 $j-i,i+j-c$를 점유한다. 거리 번호와 대각선 번호는 다른 종류로 구별한다. 같은 종류의 번호를 공유하면 충돌한다. 따라서 서로 충돌하지 않는 쌍을 $k$개 고르면 거리 번호가 모두 쓰인다. 각 쌍의 두 방향은 독립적으로 선택할 수 있어 방향을 붙이기 전과 후의 개수 차이는 정확히 $2^k$배다. [Geometry](Geometry.lean), [Orient](Orient.lean), [Count](Count.lean), [Residues](Residues.lean)가 이 대응을 증명한다.

## 2. 수열을 사용하지 않고 상수 정하기

각 칸에 음이 아닌 정수 $w$를 적은 $q\times q$ 판을 생각한다. 행과 열의 합은 모두 $D>0$이고 두 방향 대각선의 합은 각각 $D$ 이하다. 각 방향에 빈 대각선을 하나 덧붙여 대각선 수를 $2q$로 맞춘다. 대각선의 여유분은 $r=D-\sum w$다. 다음 양은 모두 정수이며 $0^0=1$로 둔다.

$$
P=\prod_{\rm cells} w^w\,\prod_{\rm lines} r^r,\qquad
U_b=((b+1)^{b+1})^3,\qquad V_b=(b^{b+1})^3.
$$

양의 정수 $x,y,b$에 대해 아래 부등식을 만족하는 격자를 찾았다고 하자.

$$
 P\,(U_b\,xq)^{qD}<D^{3qD}(V_b\,y)^{qD}.
$$

이 식이 [GridBand](GridBand.lean)의 `RichGrid`이다. [GridSource](GridSource.lean)는 유리수 $x/y$가 [상한 판정](GridCuts.lean) `Covers`를 통과하지 못하면 이런 유한한 예가 존재함을 보인다. 빈 대각선의 개수가 달라지면 양변에 같은 인수가 곱해진다.

- `Below u v`는 $u/v$보다 큰 양의 유리수에서 상한 판정에 실패한다는 뜻이다.
- `Above u v`는 $u/v$보다 작은 양의 유리수에서 상한 판정에 성공한다는 뜻이다.

[GridCuts](GridCuts.lean)의 `separated`는 아래쪽 유리수가 위쪽 유리수보다 항상 작음을 보인다. `located`는 서로 다른 양의 유리수 두 개를 주면 작은 쪽이 아래에 있거나 큰 쪽이 위에 있음을 보인다. `rounded`는 각각을 안쪽으로 더 좁힐 수 있음을 보인다. [GridWitness](GridWitness.lean)와 [GridNumeric](GridNumeric.lean)은 양쪽에 실제 유리수가 있음을 보인다. 이로써 양의 실수 하나를 유리수 비교만으로 지정한다.

## 3. 작은 격자에서 모든 큰 판으로

목표 하한 $u/v$를 택하고 그보다 큰 $x/y$에서 위의 예를 잡는다. 목표와 예 사이의 엄격한 차이를 보존하면서 다음 두 작업을 한다.

**세분.** 한 칸을 $m\times m$ 블록으로 바꾼다. 그 안의 모든 분자는 원래 값이고 새 분모는 $mD$다. 원래 대각선 여유분을 $r_j$라 하면 새 대각선 $mj+a$의 여유분은 정확히

$$
(m-a)r_j+a r_{j+1},\qquad 0\le a<m
$$

이다. [GridInterpol](GridInterpol.lean)과 [GridRefine](GridRefine.lean)은 이 식과 정수형 볼록성 부등식으로 세분 뒤에도 `RichGrid`가 성립함을 보인다.

**혼합.** 가중치가 0인 칸과 여유분이 0인 대각선이 남을 수 있다. 다음 분모 10의 격자를 같은 크기로 세분한 뒤 작은 양의 유리수 비율로 섞는다.

$$
\frac1{10}
\begin{pmatrix}
3&4&3\\4&2&4\\3&4&3
\end{pmatrix}.
$$

모든 칸이 양수이고 대각선 합의 최댓값은 $8/10$이다. [GridStrictRich](GridStrictRich.lean)는 혼합 비율을 충분히 작게 정하면 원래 부등식도 유지됨을 증명한다.

이제 이 격자의 크기 $q$와 분모 $C$를 고정한다. 원하는 $k$에 대해

$$
m=4(\lfloor k/q\rfloor+1),\qquad N=mq,\quad D=mC,\qquad 4k+2\le N\le4k+4q
$$

로 세분한다. [FoldSeed](FoldSeed.lean)의 이 선택은 목표 판이 원래 격자 크기의 배수여야 한다는 제약을 없앤다.

## 4. 여덟 칸을 한 쌍에 모으기

각 쌍 $e=(i,j)$의 두 거리 좌표에 부호와 순서를 모두 허용해 얻은 여덟 칸의 분자 합을 $W_e$로 둔다. 홀수 판은 두 배 좌표를 양축에서 한 단위 옮긴다. [FoldCells](FoldCells.lean)는 이 칸들이 모두 큰 판 안에 있고 서로 다른 쌍에서 중복되지 않음을 확인한다. $S=\sum_e W_e$라 놓고 최종 가중치를

$$
p_e=\frac{k W_e}{S}
$$

로 정한다. 그러면 $\sum_e p_e=k$가 정확히 성립한다.

[FoldLines](FoldLines.lean)는 각 거리 번호에 모이는 $W_e$의 합이 $4D$ 이하이고 부족분이 $C(4N-8(2k-1))$ 이하임을 보인다. 각 대각선 번호의 합은 $4m(C-1)$ 이하다. 이를 합산해 [FoldBalance](FoldBalance.lean)는 충분히 큰 모든 $k$에 대해, 고정된 $B$로

$$
 S\le 4kD,\qquad D\le Bk,\qquad 0\le ND-S\le Bk,\qquad k^2\le qS
$$

를 얻는다. 버린 가중치는 $k$에 비례하는 크기이고, 남긴 가중치는 적어도 $k^2/q$다.

[FoldRaw](FoldRaw.lean)는 여덟 칸씩 묶을 때와 대각선 여유분을 합칠 때 증가하는 곱을 동시에 추정한다. $d_j$를 대각선 번호 $j$의 가중치 합으로 쓰되 정규화 전의 $W_e$를 사용한다. $P$는 지금의 $N\times N$ 격자의 곱이다.

$$
\prod_e W_e^{W_e}\prod_j (4D-d_j)^{4D-d_j}
\ \le\ 128^S P \left(4^4(16D)^2\right)^{ND-S}.
$$

[FoldGap](FoldGap.lean)과 [FoldPrice](FoldPrice.lean)가 목표값 $u/v$와 $x/y$ 사이의 차이로 경계 손실을 감당한다. 고정된 다항식을 $O(k)$번 곱한 비용은 1보다 큰 고정된 비율을 $S$번 곱한 값보다 결국 작다. 이 비교에는 [RootPowers](RootPowers.lean)의 정수 부등식을 쓴다. [FoldTransfer](FoldTransfer.lean), [FoldStatic](FoldStatic.lean), [StaticEnergy](StaticEnergy.lean)는 곱의 분모와 계승을 정리해 필요한 하한을 준다. 이 단계 전체의 결론이 [`QueensFold.approximation`](FoldTheorem.lean)이다.

## 5. 한 번의 선택에서 전체 개수까지

남은 쌍 중 하나를 가중치에 따라 고른다. 한 쌍을 놓을 때 네 번호가 사용되므로 이후 선택지의 분포가 바뀐다. [VSignals](VSignals.lean)는 각 번호 주변의 남은 가중치를 추적한다. 번호가 처음 쓰이면 그 직전 값에 고정한다.

- [VPair](VPair.lean)와 [VJoint](VJoint.lean)는 서로 다른 두 번호를 함께 사용하는 쌍의 수를 제한한다. 둘 이상의 충돌을 중복으로 셀 때 생기는 오차에 이 추정이 필요하다.
- [VResponse](VResponse.lean), [VJump](VJump.lean), [VMeanSum](VMeanSum.lean)은 한 번의 최대 변화와 평균 변화의 상한을 준다. [VStep](VStep.lean)과 [VInput](VInput.lean)이 이미 고정된 번호까지 처리한다.
- [`QueensV.vertex_theorem`](VertexTheorem.lean)으로 얻은 추정과 [유한 확률 부등식](AzumaCenter.lean)을 결합하면 오류가 너무 일찍 커지는 기록을 제한할 수 있다. [Completion](Completion.lean)과 [PathBound](PathBound.lean)는 남은 쌍을 추가할 수 있게 기존 쌍 일부를 교체하고, 동일한 완성 배치가 여러 기록에서 나오는 횟수를 제어한다.

이 과정에서 얻은 하한과 [GridTheorem](GridTheorem.lean)의 상한을 [GridLimit](GridLimit.lean)이 결합한다. 각 단계의 구체적인 상수와 확률 표기는 [보충 자료 5–7절](Bridge.ko.md)에 있다.

## 6. 극한을 유리수 구간으로 읽기

[GridPrecision](GridPrecision.lean)의 `grid_limits`는 두 수열이 각각 격자 상수와 그 절반에 대한 모든 하한과 상한을 결국 만족함을 보인다. `grid_precision`은 분모 $b=100+2p$에서 아래쪽에 속하는 마지막 분자 $i$를 찾는다. $(i+1)/b$가 아래쪽에 속하지 않으므로 `located`에 의해 $(i+2)/b$는 위쪽에 속한다.

`grid_interval`은 두 나머지에 필요한 네 시작점을 하나로 합치고 정확한 $2^k$ 인수를 적용한다. 결과가 [`quarter_turn_growth`](Main.lean)이다. 따라서 두 정규화 수열은 각각 폭 $2/b$와 $1/b$인 구간에 결국 들어간다. $p$를 임의로 크게 잡을 수 있으므로 이 진술은 두 극한을 동시에 결정한다.

일반 N-퀸의 수열과 관련된 `grid_comparison`은 별도 정리다. `quarter_turn_growth`는 `OrdinaryRoots`, `ToroidalLower` 또는 일반 N-퀸 해의 개수 $Q(n)$를 사용하지 않는다.
