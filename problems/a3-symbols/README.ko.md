# He–Li–Yang의 A₃ 심벌 차원 공식

**원고 G · 2026년 12월 22일 · 영문 증명 초안 6쪽**

[English](README.md) · [전체 ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/a3-symbols/a3-symbols.zip) · [논문 PDF](a3.pdf) · [LaTeX](a3.tex) · [arXiv용 소스 ZIP](a3-arxiv.zip) · [원문과 문제 정의](PROBLEM.md) · [무게 7까지 직접 검산](checks/README.md)

[Lean 최종 정리](lean/A3/Main.lean) · [Lean 코드와 논문 ZIP](a3-lean.zip) · [커널 재검사 로그](lean/replay.txt) · [정리와 공리 출력](lean/statements.txt)

펜타 래더 파인만 적분의 심벌에 쓰이는 아홉 글자 중 첫 글자로 $u,v,w$만 허용하자. 이때 적분 가능 조건을 만족하는 무게 $k$의 심벌이 몇 차원인지 묻는 문제다. [He–Li–Yang의 원논문 §2.4](https://arxiv.org/pdf/2103.02796v3#page=17)에 나온 추측에 대해 다음 식을 모든 무게에서 유도했다.

$$
\boxed{d_k=\frac32\,4^{k-1}+2\cdot3^{k-1}-2^{k-2}\qquad(k\ge1)}
$$

대상은 유리수 계수의 심벌 공간이며 곱으로 얻는 심벌도 센다. 원문에서 이어서 논의하는 추가 인접 조건과 개별 파인만 적분의 값은 이 정리의 범위 밖이다.

## Lean 4 검증

[최종 정리 A3.conjecture](lean/A3/Main.lean)는 모든 양의 정수 $k$에 대해 위 등식을 증명한다. 유일한 가정은 $1\le k$이다. 마지막 항의 지수는 정수로 처리하므로 $k=1$에서도 $2^{-1}=1/2$가 된다. [생성함수 항등식](lean/A3/Series.lean)과 무게 0의 차원 $d_0=1$도 증명했다.

- **문제 정의**는 [원래 아홉 다항식](lean/A3/Polynomial.lean)을 미분한 뒤 [유리함수체에서의 쐐기곱](lean/A3/Rational.lean)을 모든 인접 자리에 적용한다. 첫 자리의 세 글자 제한과 무게 조건은 [A3.mem_symbolSpace](lean/A3/Main.lean)에 명시돼 있다.
- **핵심 논증**은 [정규형에서의 유일성](lean/A3/Unique.lean)과 [임의의 정규형 계수에 대한 확장](lean/A3/Extension.lean)이다. 두 방향을 합친 선형 동형 A3.symbolEquiv로 차원을 세었다. 원고 6절에서 이 증명을 설명한다. 2~5절의 PBW 논증은 별도의 수학적 증명으로, 개별 보조정리를 Lean에 옮기지는 않았다.
- **검증 결과**는 Lean 4.24.0과 Mathlib v4.24.0에서 프로젝트 26개 모듈의 선언 730개 전부가 커널 재검사를 통과했다. Lean과 Mathlib 등의 외부 의존성은 미리 불러왔다. 사용 공리는 propext, Classical.choice, Quot.sound 세 가지다. 미증명 부분, 사용자 정의 공리, 네이티브 판정에 의존하는 증명은 없다.

[재현 안내](lean/README.md)에 따라 lean 폴더에서 아래 명령을 실행하면 된다.

~~~sh
lake exe cache get
bash verify.sh
~~~

## 논문 2~5절의 PBW 증명

1. **아홉 글자를 다섯 점의 차이로 바꾼다.** [변수 변환](PROBLEM.md)을 쓰면 로그 미분의 기저는 $0,1,X,Y,Z$ 사이의 아홉 쌍에 대응한다. 같은 끝점을 갖는 쐐기곱을 줄이고 부분분수의 유일성을 쓰면, 독립인 적분 가능 조건이 $2\cdot3+2\cdot4+3\cdot4=26$개임을 얻는다.
2. **첫 자리만 제한한다.** 모든 인접 자리의 쐐기곱 조건을 쌍대화하면 리 대수 $\mathfrak g$의 보편 포락 대수가 나온다. 첫 글자 공간을 소멸시키는 여섯 원소로 만든 리 부분대수를 $\mathfrak h$라 하자. 첫 자리 조건은 오른쪽 아이디얼 $\mathfrak h U(\mathfrak g)$를 없애는 것과 같다. 푸앵카레–버코프–비트 정리에 의해 원하는 생성함수는 두 포락 대수의 힐베르트 급수의 비다.
3. **점 $Y$를 지우는 사상의 핵을 정확히 구한다.** 원고 4쪽의 명제 4가 이 계산을 담당한다. 작용표 (10)으로 한쪽 포함 관계를 얻고, $e$가 한 번 들어가는 괄호는 두 유도 작용으로 복원한다. $e$가 여러 번 들어가는 괄호는 더 낮은 차수의 두 원소를 이용해 귀납적으로 처리한다.
4. **단어를 세어 계수를 읽는다.** 자유 결합 대수에서 문자 $b$가 나타날 때마다 자르면 분해가 유일하다. 이 성질로 핵의 급수를 구해 다음 결과를 얻는다. 아래 $H$는 보편 포락 대수의 힐베르트 급수다.

$$
H_{\mathfrak g}=\frac1{(1-2t)(1-3t)(1-4t)},\qquad
H_{\mathfrak h}=\frac1{(1-t)(1-5t+5t^2)}.
$$

$$
1+\sum_{k\ge1}d_kt^k=\frac{H_{\mathfrak g}}{H_{\mathfrak h}}
=1+\frac{3t}{2(1-4t)}+\frac{2t}{1-3t}-\frac{t}{2(1-2t)}.
$$

## 원래 좌표에서의 독립 검산

[Python 코드](checks/check_symbols.py)는 원논문의 아홉 다항식에서 직접 출발한다. 분모를 없앤 쐐기곱의 계수를 비교하고, 각 무게에서 마지막 두 자리의 선형 조건을 유리수 위에서 소거한다. 차원 공식은 계산을 마친 뒤 대조할 때만 사용한다.

| 무게 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 원논문 제시값 | 3 | 11 | 40 | 146 | 538 | 2006 | — |
| 직접 계산 | 3 | 11 | 40 | 146 | 538 | 2006 | 7570 |

무게 7에서는 변수 18,054개에 대한 행렬의 랭크가 10,484이므로 해공간 차원은 7,570이다. 전 무게에 대한 증명은 원고 2~5쪽에 있다.

아래 명령은 이 폴더에서 실행한다. 검산에는 Python 3.9 이상의 표준 라이브러리만 사용한다. ZIP에는 외부 그림이나 별도 참고문헌 파일 없이 컴파일할 수 있는 단일 소스가 들어 있다.

~~~sh
python3 checks/check_symbols.py 7
pdflatex -no-shell-escape -halt-on-error a3.tex
pdflatex -no-shell-escape -halt-on-error a3.tex
pdflatex -no-shell-escape -halt-on-error a3.tex
~~~

## 관련 문헌과 검토 상태

- 무게 2에서 세 조건의 차이가 드러난다. [Harrington–Spradlin 식 (3.1)–(3.2)](https://arxiv.org/pdf/1512.07910v2#page=7)의 첫 글자 제한이 없는 공간은 차원이 55다. 첫 글자를 $u,v,w$로 제한하면 11이고, [He–Li–Yang의 인접 조건](https://arxiv.org/pdf/2103.02796v3#page=17)까지 더하면 8이다. 이 원고의 대상은 두 번째 경우다.
- [He–Li–Tang–Yang 식 (2.14)](https://arxiv.org/pdf/2106.03709v2#page=15)은 서로 겹치는 두 $A_2$ 알파벳에서 첫 두 자리를 제한한 경우를 센다. 이 원고는 $A_3$의 첫 자리 제한에 따른 보정 인자 $1/H_{\mathfrak h}$를 직접 구했다.
- INSPIRE에서 수열 일부로 검색하고 원논문의 인용 문헌과 관련 arXiv 논문을 확인했다. 조사한 범위에서 동일한 명제의 선행 증명을 찾지 못했다. 최초성은 확정하지 않았다.

저자의 요청으로 OpenAI Codex가 수학적 유도, 원고와 코드 작성, 내부 검토를 수행했다. 독립적인 인간 연구자의 심사는 아직 받지 않았으며 arXiv에는 제출하지 않았다.
