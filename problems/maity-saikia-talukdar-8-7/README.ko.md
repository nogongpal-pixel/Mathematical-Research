# Maity–Saikia–Talukdar 추측 8.7의 무조건부 Lean 증명

[논문 PDF](proof.pdf) · [Lean 정리](lean/MST87/Count.lean) · [검증 기록](verification.txt) · [English](README.md)

[원문](https://arxiv.org/pdf/2612.30124v1#page=22) 22쪽에서 제시한 세 수열 전체를 다룬다. 임의의 자연수 n과 B ∈ {1365, 2373, 2877}에 대하여

    t(3528n+B) ≡ 0 (mod 512).

여기서 t(m)은 홀수 차이에 제한이 있는 m의 오버파티션 개수다. n = 0도 포함한다.

## 어디부터 읽을까

| 확인할 내용 | 파일 | 정리 또는 정의 |
|---|---|---|
| 원문에 따른 양의 부분과 윗줄 표시 | [Original.lean](lean/MST87/Original.lean), [Gaps.lean](lean/MST87/Gaps.lean) | Gaps.Original, Gaps.Valid, Gaps.Allowed |
| 유한성과 생성함수의 계수 일치 | [Original.lean](lean/MST87/Original.lean) | Gaps.original_finite, Gaps.original_count |
| 원소 수의 512 배수성 | [Count.lean](lean/MST87/Count.lean) | conjecture_8_7_dvd |
| t의 세 합동식 | [Theorem.lean](lean/MST87/Theorem.lean) | conjecture_8_7, all_three |
| 생성함수의 곱 | [Whole.lean](lean/MST87/Whole.lean) | TT_clear |
| 모든 n에 대한 72분할 | [ShortFinal.lean](lean/MST87/ShortFinal.lean) | seventy_two, equiv_seven |
| 7분할 항등식 | [Theorem.lean](lean/MST87/Theorem.lean) | Seven.seventh_dissection |

경로는 lean/MST87/에서 시작하고 정리의 이름에는 MST87.이 붙는다. 프로젝트 진입점은 lean/MST87.lean이다. Main.lean, ShortOrbit.lean 등에는 초기에 검토한 Radu 판정법 경로도 남겨 두었다. Replay.lean은 최종 증명이 이 경로의 외부 가정과 초기 계수 검사에 의존하면 중단한다.

## 원문과의 대응

원문 2쪽처럼 양의 부분을 내림차순으로 쓴다. 각 항은 크기와 윗줄 표시 여부를 나타내는 쌍이다. 같은 크기 중 마지막 항에만 표시할 수 있다. 바로 다음 항과의 차이가 홀수이면 더 큰 항은 반드시 표시한다. 마지막 항은 0과 비교한다. Gaps.Original은 이 규칙을 오른쪽부터 확인한다. 원문 정의에 해당하는 이 집합에는 길이 제한이나 0으로 채운 항이 없다.

Gaps.original_count는 이 집합의 크기가 t(m)임을 증명한다. TT_clear는 t의 생성함수와 f₁ f₂의 곱이 f₃임을 증명한다. 여기서 $f_d=\prod_{j\ge1}(1-q^{dj})$이다. Count.lean에는 원소 수가 512의 배수라는 정리와 정수 합동식 정리가 모두 있다.

## 증명의 흐름

1. 모든 $n$에 대해 $t(72n+69)\equiv128[q^n]f_1^{14}f_3^3\pmod{512}$를 유도한다. 따라서 $i=18,32,39$에서 $[q^{49n+i}]f_1^{14}f_3^3\equiv0\pmod4$를 보이면 충분하다.
2. e(q)=q f₂₄라 놓고 e(q)¹⁴ e(q³)³을 지수의 나머지에 따라 분리한다. 세 목표 지수는 7(168n+65), 7(168n+113), 7(168n+137)이 된다. 7로 나눈 후의 나머지는 각각 2, 1, 4이다.
3. Euler와 Jacobi 전개, 격자점 사이의 전단사, 7개 성분의 곱셈 공식을 증명한다. 특수한 4차 관계식으로 유한 다항식 항등식을 검증한다. TableSound.lean과 Projected.lean은 이 계산과 실제 급수의 성분을 연결한다.
4. 7분할한 식의 우변에서 세 나머지류의 계수가 모두 4의 배수가 됨을 보여 결론을 얻는다. 필요한 유한 다항식 계산은 Lean 커널이 검사한다.

## 재현 방법

Lean 4.24.0과 mathlib v4.24.0을 사용했다. elan, Git, Bash가 있는 환경에서 ZIP을 푼 뒤 아래 명령을 실행한다. 처음 실행할 때는 의존성을 내려받기 위한 인터넷 연결이 필요하다.

    cd lean
    lake exe cache get
    bash check.sh

세부 절차는 check.sh, Audit.lean, targets.txt, Replay.lean에 있다. #check로 명제를 출력하고 #print axioms로 공리를 확인한다. 이어서 --trust=0으로 Lean의 빈 환경에 기본 몫 선언을 설치하고 대상 정리와 그 의존성을 다시 검사한다. 재검사 뒤 정리의 타입과 증명항을 원본과 비교한다.

- Lean 파일 111개와 8,869행의 소스
- 검사 대상 57개, 의존성 포함 18,711개 선언
- 확인된 공리는 propext, Classical.choice, Quot.sound
- sorry, admit, native_decide, 사용자 정의 공리 없음

verification.txt는 최종 재검사 기록이다. notes/의 해설과 Python 보조 계산은 Lean 실행에 쓰이지 않는다. Python 재현에는 sympy와 python-flint 0.9.0이 필요하다. 저자의 요청에 따라 OpenAI Codex가 증명, 원고, Lean 코드와 검증 도구를 작성했다. 검증 범위는 위 Lean 명제와 증명항에 한정된다.
