# Guillaume Lang 추측 VI의 반례

영문 연구 초안 4쪽 · 2026년 12월 22일

**Model ID:** GPT-6 (exact ID unavailable)

[논문 PDF](lang-vi.pdf) · [LaTeX](lang-vi.tex) · [arXiv용 소스 ZIP](lang-vi-arxiv.zip) · [논문과 코드 전체 ZIP](lang-vi-bundle.zip) · [Lean 검증 범위](lean/README.md) · [유리수 계산 결과](checks/results.txt)

## 결론

Guillaume Lang이 [SciPost Phys. 7, 055 (2019) 제5절](https://scipost.org/SciPostPhys.7.4.055/pdf#page=9)에서 제시한 추측 VI의 교대부호 조건은 $n=12$에서 깨진다. $h=\gamma+2$라 하면 원문 식 (30)은 다음과 같다.

$$
\frac{p(\gamma)}{\pi^2/3}=\left(\frac{\gamma}{h}\right)^3
\sum_{n\ge 0}\frac{\pi^{2n}}{h^{3n}}\mathcal P_n(\gamma).
$$

| 원문 주장 | 결과 |
|---|---|
| 식 (30)의 유리계수 다항식 전개 | 강결합 형식 전개와 충분히 큰 양의 결합상수에서 증명 |
| 차수 | $\mathcal P_0=1$, $n\ge1$에서 정확히 $n-1$ |
| 식 (33)의 최고차항 계수 | 모든 $n\ge1$에서 $3(-4)^{n+1}/((2n+1)(n+2))$ |
| 교대부호 | $n=0,\dots,11$까지 일치. $n=12$에서 상수항과 일차항이 모두 음수 |

$$
\begin{aligned}
\mathcal P_{12}(0)&=-\frac{4630710107386629062656}{432684797065192546875},\\
\mathcal P_{12}'(0)&=-\frac{849982704774990440431616}{112177539979864734375}.
\end{aligned}
$$

상수항부터 차수 순으로 부호를 쓰면 $-,-,+,-,+,-,+,-,+,-,+,-$이다. 여기서 0은 **다항식의 상수항을 읽기 위한 대입값**이다. 실제 압력을 결합상수 0에서 계산할 필요가 없다.

## 원논문의 계산 범위

[Lang의 추측 VI와 식 (30)–(31)](https://arxiv.org/pdf/1907.04410v4#page=8)에 따르면 원논문은 $\gamma^{-20}$까지 전개하고 $\mathcal P_0$부터 $\mathcal P_5$까지 제시했다. 식 (30)에서 $\mathcal P_{12}$에 곱하는 인자는 $\gamma^3/(\gamma+2)^{39}$에 비례한다. 따라서 $\mathcal P_{12}$의 일차항과 상수항은 각각 $\gamma^{-35}$와 $\gamma^{-36}$에서 처음 기여하므로 원논문의 계산 범위를 벗어난다.

## 왜 이 다항식으로 결정되는가

원래의 두 적분방정식에서 상수 커널을 분리한다. $v=2/h$와 $u=\pi^2/h^2$를 독립변수로 놓고 정규화된 압력을 $Q(u,v)$로 쓰면, $Q_n(v)=[u^n]Q$는 $n>0$에서 상수항이 없고 차수가 $n$ 이하이다. 따라서 $\mathcal P_n(\gamma)=h^n Q_n(2/h)$가 된다. 원고 제3절은 $\pi^2$의 초월성을 이용해 같은 강결합 전개를 주는 다른 유리계수 다항식족이 없음을 증명한다. 약결합 영역 전체의 수렴은 주장하지 않는다.

원고 제4절의 점화식에서 $v=1+\epsilon$, $\epsilon^2=0$으로 계산하면 반례에 필요한 두 계수를 한꺼번에 얻는다. 각 차수의 다항식에 대해 유한한 대수 연산만 수행한다.

## 검증과 재현

Python 3.9 이상의 표준 라이브러리로 다음 명령을 실행한다.

    python3 checks/verify_lang.py

[압력 적분식](checks/pressure.py), [바닥상태 에너지](checks/fredholm.py), [베테 계수함수의 역함수](checks/rapidity.py)에서 출발한 세 계산으로 $n=0,\ldots,12$의 모든 계수를 대조한다. 원문 식 (31)의 여섯 다항식과 식 (33)의 최고차항도 비교한다.

[Lean 검증](lean/README.md)은 두 계수를 결정하는 유리수 점화식의 390개 항목과 최종 계산, 부호 판정을 대상으로 한다. [재검사 기록](lean/replay.txt)에서 프로젝트 선언 51개의 검사를 확인할 수 있다. 원고의 해석적 유도, 수렴 및 유일성 증명은 Lean의 범위 밖이다.

원고는 pdflatex로 lang-vi.tex를 두 번 컴파일해 만든다. OpenAI Codex가 증명, 원고, 계산 및 검증 코드를 작성했다. 독립적인 사람 전문가의 심사와 arXiv 제출은 진행하지 않았다. 최초성은 확정하지 않았다.
