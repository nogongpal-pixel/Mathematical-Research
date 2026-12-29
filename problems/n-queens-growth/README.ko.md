# 90도 회전대칭 N-퀸 해의 성장률

**Jeongmu Ryu** · 연구 초안 · 2026년 12월 29일

[English](README.md) · [영문 논문 11쪽](proof.pdf) · [LaTeX](main.tex) · [Lean 주정리](lean/Main.lean) · [검증 기록](lean/verification.txt) · [전체 ZIP](n-queens-growth.zip)

[앞선 연구](https://github.com/nogongpal-pixel/Mathematical-Research/tree/main/problems/n-queens-universal)는 어느 크기의 판에 해가 있는지를 다뤘다. 이번 논문은 [Hexagon 18번 2항](https://hexagonmath.org/pdf/2612.08091v1#page=38)에서 묻는 해의 개수와 성장률을 다룬다.

## 무엇을 세었나

한 변이 $n$칸인 체스판에 서로 공격하지 않는 퀸 $n$개를 놓는다. 판을 90도 돌려도 놓인 칸의 집합이 같은 배치의 수를 $a(n)$이라 쓰고, $k=\lfloor n/4\rfloor$로 둔다. 중심을 제외한 퀸은 네 개씩 한 묶음을 이룬다. 각 묶음에는 독립적으로 고를 수 있는 두 방향이 있으므로 방향 선택을 제외하면 $B(n)=a(n)/2^k$개다. 예컨대 $n=20$에서는 $480=2^5\cdot15$이다.

## 주정리와 검증 범위

$n=4k,4k+1$에서 두 수열의 $k$제곱근을 판의 크기로 나누면 다음 극한을 얻는다. 나머지 두 경우의 개수는 0이다.

$$
\frac{\sqrt[k]{a(n)}}n\to\Lambda,\qquad
\frac{\sqrt[k]{B(n)}}n\to\frac{\Lambda}{2},\qquad
0.13<\Lambda<0.1992.
$$

- [정리 1](proof.pdf#page=1)의 $\Lambda$는 유한 유리수 격자에 관한 식 (1)로 정의한다. [Lean 증명](lean/GridPrecision.lean)은 두 수열을 원하는 만큼 좁은 유리수 구간에 가두는 정수 부등식을 사용한다.
- [따름정리 5](proof.pdf#page=9)는 Simkin의 연구를 인용해 $\Lambda=e^{-\alpha}$를 얻는다. 일반 N-퀸과 비교하는 Lean 정리 `grid_comparison`은 `OrdinaryRoots Below Above`를 가정한다. `quarter_turn_growth`는 이 가정을 사용하지 않는다.
- [한국어 증명 안내](lean/Proof.ko.md)와 [형식화 해설](lean/README.ko.md)에서 증명 순서를 확인할 수 있다. [보충 자료](lean/Bridge.ko.md) 9절의 ‘세 번째 입력’은 이전 버전을 가리킨다. 현재 정리의 가정은 [Main.lean](lean/Main.lean)에 적혀 있다.

## 재현 방법

저장소 최상위에서 `bash problems/check.sh n-queens-growth`를 실행한다. 전체 ZIP을 풀었다면 `bash lean/check.sh`를 실행한다. Python 3.10 이상, Bash와 Lean 4.19.0이 필요하다. [작은 판의 계산](counts.csv)과 논문에 나온 정수 비교를 검사하고 Lean 소스를 새로 빌드해 커널 검사를 진행한다.

[논문 소스 ZIP](Hexagon-source.zip)은 `main.tex`을 pdfLaTeX로 두 번 컴파일한다. [Lean 전용 ZIP](QueensFormal-v3.zip)은 압축을 푼 뒤 `QueensFormal` 폴더에서 `python3 check.py`를 실행한다.

Jeongmu Ryu의 요청에 따라 OpenAI Codex가 논증과 원고, Lean 증명 및 검산 코드를 작성했다. [선행연구 조사](Sources.md)의 범위는 한정되어 있으며 최초 해결 여부와 독립적인 동료 심사는 확인되지 않았다.
