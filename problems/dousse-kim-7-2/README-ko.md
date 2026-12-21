# Dousse–Kim 추측 7.2

[원문 18쪽](https://arxiv.org/pdf/1701.07915v2#page=18)에 나온 7.2만 다룬다. 윗줄을 표시한 부분의 개수를 세는 변수 t를 1로 두면, 모든 양의 정수 m,n에서 오버파티션 다항식의 계수열은 단봉이다. 같은 최댓값이 이어지는 경우도 허용한다. 형식적 증명은 한 변이 0일 때도 포함한다.

## 어떤 파일을 읽으면 되나

- [한국어 해설](paper/DK72-ko.pdf)과 [LaTeX 원본](paper/DK72-ko.tex). Noto Serif CJK KR과 Noto Sans CJK KR을 설치한 환경에서 XeLaTeX으로 컴파일한다.
- [영문 증명](paper/DK72.pdf)과 [LaTeX 원본](paper/DK72.tex). pdfLaTeX을 두 번 실행하면 된다.
- [Lean 최종 정리](Lean/Main.lean) 중 `DK72.conjecture_7_2`는 원문 식 (2.3)의 점화식을, `DK72.conjecture_7_2_polynomial`은 식 (2.2)의 가우스 다항식 전개를 사용한다. [`DK72.original_coeff`](Lean/Origin.lean)는 두 표현의 계수가 모든 차수에서 일치함을 보인다.
- [정리의 타입과 공리](Lean/logs/types.txt) 및 [빈 환경에서 의존성을 재검사한 기록](Lean/logs/replay.txt)
- [논증과 별도 검산의 범위](checks/CROSSCHECK.md)
- [폭 5와 6에서 Lean이 사용한 직접 증명](Widths.md)

## 증명의 흐름

대칭성으로 m ≤ n이라 둔다. 윗줄이 있는 부분의 개수가 k인 항은 (mn+k)/2를 중심으로 대칭이고 단봉이다. 서로 다른 k에서 봉우리의 위치가 다르므로 합의 단봉성은 따로 증명해야 한다. 모든 중심의 왼쪽과 오른쪽은 가우스 이항계수의 단봉성으로 처리한다. 가운데에서는 2a_d ≥ a_{d−1}+a_{d+1}을 보이면 증가량이 차례로 작아진다.

1. m ≤ 6일 때 Lean은 일차차분으로 직접 단봉성을 보인다. PDF는 이 범위에서 준다항식과 뉴턴 전진차분을 쓰는 별도의 방법을 제시한다.
2. 7 ≤ m ≤ n ≤ 99는 Lean 커널 안에서 점화식을 계산한다. 248비트 단위로 묶은 정수의 자릿값이 실제 계수와 일치함을 증명한다.
3. 7 ≤ m ≤ n이고 n ≥ 100이면 중앙 이차차분을 푸리에 적분으로 쓴다. 원점 부근의 기여는 정규화 후 5/2 이상이다. 나머지의 절댓값은 2 미만이다. 따라서 차분은 양수다. 이 범위는 무한하며, 300을 넘는 모든 짧은 변에 대한 별도 부등식까지 포함한다.

## 검증 방법

Lean 폴더에서 Git과 elan이 준비된 환경으로 다음 명령을 실행한다.

```sh
lake exe cache get
bash check.sh
```

신뢰 수준 0의 Lean 자체 커널을 쓴다. 독립 구현 커널에 의한 검사는 수행하지 않았다. 최종 정리 두 개와 보조정리 14개를 검증하기 위해 총 41,260개 선언을 재검사했다. 최종 정리는 m,n 이외의 수학적 가정이 없다. 큰 정수 계산이 있어 여유 메모리가 충분한 환경을 권장한다.

PDF의 계산은 checks 폴더에서 아래 명령으로 재현할 수 있다. 마지막 두 검사는 다른 식을 쓰는 독립 구현이다. C++ 검사에 GMP 개발 라이브러리가 필요하다.

```sh
python3 dk_small.py
python3 dk_tail.py
python3 independent_tail.py
g++ -O2 -std=c++17 independent_box.cpp -lgmpxx -lgmp -o independent_box
./independent_box
```

OpenAI Codex가 증명을 개발하고 논문과 Lean 코드를 작성했다. 인간 동료 심사나 최초성 확인은 거치지 않았다.

## 재현 결과

Mathlib 캐시를 준비한 뒤 별도의 빈 빌드 폴더에서 check.sh를 실행했다. 프로젝트 모듈 35개의 소스와 컴파일 결과가 첫 실행과 각각 일치했고, 최종 정리와 보조정리의 타입·공리 출력 및 커널 재검사 기록도 처음과 같았다. Lean/logs/build.txt에서 순차 빌드 목록을 확인할 수 있다.
