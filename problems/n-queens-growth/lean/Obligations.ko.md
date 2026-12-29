# 첫 번째 검증 경로의 가정

이 문서는 첫 번째 경로의 수식을 보존한 기록이다. 현재의 [주정리](Main.lean)는 다른 경로로 두 수열의 극한을 증명한다. 아래 내용은 일반 N-퀸과 비교하려던 이전 경로에 한정된다. [검증 범위](README.ko.md)와 [증명 안내](Proof.ko.md)를 함께 보자.

[Transfer.lean](Transfer.lean)의 `conditional_growth`에 필요한 명제를 자연로그로 풀어 썼다. 아래 로그 표현과 원고의 해석학적 논증은 검토를 위한 설명이다. 실제 Lean 코드는 모든 분모를 없앤 정수 부등식을 사용한다.

$n=4k+1-c$, $c\in\{0,1\}$로 둔다. 아래 첫 두 항목은 각각의 양의 정수 $m$을 고정하고 충분히 큰 모든 $k$에 대해 보여야 한다.

## 하한에서 필요한 분포

[MarginalLower.lean](MarginalLower.lean)의 `MarginalEstimate k c m`은 유한한 선택 기록들의 목록과 양의 정수 가중치를 요구한다. 기록 $p$의 가중치를 $w_p$, 전체 가중치를 $M$이라 하자. 기록은 길이

$$
T=k-\left\lfloor\frac{k}{(\lfloor\log_2 k\rfloor+2)^2}\right\rfloor
$$

이하다. 성공으로 표시한 기록은 길이가 $T$이고 충돌이 없는 정방향 쌍들로 이루어져야 한다. 남은 임의의 거리 번호 두 개마다 서로 다른 교체 후보가 적어도 $18(k-T)$개 필요하다. [Completion.lean](Completion.lean)의 `Rich`와 [Sharp.lean](Sharp.lean)의 `Successful`에 정확한 조건이 있다.

- 실패 기록의 가중치 합을 $F$라 하면 $F(\lfloor\log_2 k\rfloor+2)^2\le M$이어야 한다.
- $r_{ie}=a_{ie}/b_{ie}$는 $i$번째 단계에서 실제로 선택한 쌍 $e$의 조건부 선택 확률의 역수에 대한 하한이다. 모든 해당 이력에서 성립해야 한다. 분모는 양수다.
- $f_{ie}$는 $i$번째 단계에서 $e$를 선택한 기록들의 가중치 합이다. 중단 후의 빈 기호는 합에 넣지 않는다. $Q(n)>0$이고 실제로 관측된 항의 $r_{ie}>0$일 때 남은 곱 부등식을 로그로 쓰면 다음과 같다.

$$
\frac{1}{M}\sum_{i,e:\,f_{ie}>0} f_{ie}\log r_{ie}
\ \ge\ \frac14\log Q(n)+\log(T!)-k\log2
-\frac{\lfloor k/2\rfloor}{8m}\log2.
$$

[GreedyMarginal.lean](GreedyMarginal.lean)이 이 부등식을 기록의 조건부 확률에 관한 부등식으로 옮긴다. [WeightedChain.lean](WeightedChain.lean), [Failure.lean](Failure.lean), [PathBound.lean](PathBound.lean)을 거쳐 전체 해의 하한이 나온다. 원고가 제시한 무작위 선택 과정에서 필요한 확률 집중과 주변 확률의 추정이 아직 남았다.

## 상한에서 필요한 엔트로피 비교

[Envelope.lean](Envelope.lean)의 `ProfileBound k c m`은 이미 정의된 유한 표본공간에 대한 수치 부등식이다. 순서를 붙인 완전 짝짓기의 개수를 $N$, 쌍의 개수를 $K=3k$라 한다. 실제 쌍 $e$가 나오는 기록 수를 $q_e$, 실제 쌍들이 대각선 번호 $\ell$을 사용하지 않는 기록 수를 $s_\ell$로 쓴다. $p_e=q_e/N$, $z_\ell=s_\ell/N$, $\phi(x)=-x\log x$, $\phi(0)=0$으로 두자.

[RealProfile.lean](RealProfile.lean)과 [DummyEnergy.lean](DummyEnergy.lean)은 $\sum p_e=k$, $\sum z_\ell=2k$와 각 거리 번호의 총 사용 확률이 1임을 정수로 검증한다. $N>0$이고 $Q(n)>0$이면 남은 상한 조건은 다음과 같다.

$$
\begin{aligned}
&\sum_e\phi(p_e)+\sum_\ell\phi(z_\ell)+k\log 2\\
&\quad +\frac53\big(\log(K!)-K\log K\big)
 + 2k\log(2k)-\log((2k)!)\\
&\hspace{2cm}\le \frac14\log Q(n)+\frac{k\log2}{16m}.
\end{aligned}
$$

계승을 포함한 둘째 줄은 스털링 공식으로 $-3k+O(\log k)$다. 이 부등식을 원고의 방법으로 얻으려면 격자 밀도의 좌표 주변분포와 대각선의 선형 보간을 검증하고, 연속 엔트로피의 최댓값을 일반 N-퀸 점근식에 연결해야 한다. [Variational.lean](Variational.lean)의 `finite_upper`는 이 비교에 앞서는 유한한 경우의 수 부등식이다.

## 일반 N-퀸 극한

[RootLimit.lean](RootLimit.lean)의 `OrdinaryRoots L U`는 모든 양의 유리수 $a/b$를 기준으로 일반 해의 극한을 검사한다. 목표값을 $\lambda$라고 하면 $a/b<\lambda$일 때 충분히 큰 $n$에서 $(an)^n\le b^nQ(n)$, $a/b>\lambda$일 때 그 반대가 필요하다. 이들은 [Simkin의 정리](https://arxiv.org/abs/2107.13460v3)에서 얻어야 하는 입력이다.

`conditional_growth`는 이 입력들과 유리수 집합의 조밀성 조건에서 회전대칭 해 전체에 대한 같은 비교와, $2^k$로 나눈 개수에 대한 $\lambda/2$ 비교를 증명한다. 두 개의 극한값을 구체적인 실수로 지정하는 단계도 이 외부 정리에 의존한다.
