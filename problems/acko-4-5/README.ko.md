# Andrews–Chan–Kim–Osburn 오버파티션 급수의 양의 계수 전개

[English](README.md) · [영문 논문](proof.pdf) · [LaTeX](proof.tex) · [arXiv용 소스](acko-arxiv.zip) · [전체 ZIP](acko-4-5.zip) · [커널 검증 기록](verification.txt)

**원고 K · 2026년 12월 23일**

[원문 11쪽의 두 생성함수](https://arxiv.org/pdf/1309.0381v2#page=11)로 정의한 $A_k(n)$과 $B_k(n)$에 대해 [식 (4.5)](https://arxiv.org/pdf/1309.0381v2#page=13)를 증명했습니다. 모든 $k\ge1$, $n\ge0$에서 다음이 성립합니다.

- $n<2k-1$이면 두 계수가 모두 0입니다.
- $n\ge2k-1$이면 $A_k(n)>B_k(n)$입니다.

[Kim–Kim–Seo 정리 1.1](https://arxiv.org/pdf/1309.3669v4#page=3)은 $k$를 고정하고 충분히 큰 $n$에서 엄격한 부등식을 증명했습니다. 이번 원고는 등호가 성립하는 범위까지 결정합니다.

## 증명 방법

$h=2k-1$이라 놓고, 두 급수의 차를 각 항의 계수가 음이 아닌 급수로 바꿉니다. 논문 정리 1.2에서 첫 항은 다음과 같습니다.

$$
\frac{q^h}{(1-q)(1-q^2)\cdots(1-q^h)}.
$$

분모에 $1-q$가 있으므로 첫 항만으로도 $h$차 이상의 모든 차수에 양의 계수가 생깁니다. 나머지 항은 가우스 이항계수의 점화식과 약분을 이용해 음이 아닌 계수만 가짐을 보입니다.

| Lean 파일 | 검증 내용 |
| --- | --- |
| [Base](lean/ACKO/Base.lean) · [Bridge](lean/ACKO/Bridge.lean) | 오버파티션 생성함수의 계수, 홀수·짝수 길이별 합과 부분 세타식의 관계 |
| [Step](lean/ACKO/Step.lean) · [Stable](lean/ACKO/Stable.lean) | 유한합에서의 상쇄와 차수별 계수의 안정화 |
| [Limit](lean/ACKO/Limit.lean) · [Theta](lean/ACKO/Theta.lean) | 보조 급수의 값과 원래 급수와의 일치 |
| [Positive](lean/ACKO/Positive.lean) | 가우스 이항계수의 점화식과 양수성 |
| [ACKO](lean/ACKO.lean) | `positive_expansion`, `acko_4_5`, `strict_iff`, `equality_iff` |

## 중복된 금지 조건

원문 급수에는 두 금지 크기가 같을 때도 인자가 두 개 남습니다. 논문 5절에서는 필요한 부분을 꺼낸 뒤 윗줄 없는 부분에서 같은 크기를 한 번만 금지하는 규칙을 따로 분석했습니다. $k=1$이고 길이가 4이면 두 금지 크기가 모두 10입니다. $n=45$에서 원문 급수의 차는 $29{,}589$이고 한 번만 금지한 경우의 차는 $-5$입니다. 별도의 [직접 열거 코드](check_strings.py)와 [출력](strings.txt)을 제공합니다. Lean의 일반 정리는 원문의 두 생성함수를 대상으로 합니다.

## 검증 재현

Bash 4 이상, Git, elan이 설치된 환경에서 이 폴더 또는 전체 ZIP을 푼 폴더에서 실행합니다. ZIP 안에서는 `sha256sum -c SHA256SUMS.txt`로 파일 무결성도 확인할 수 있습니다.

```sh
(cd lean && lake exe cache get)
bash lean/check.sh
python3 -B check_strings.py
```

Lean 4.24.0과 Mathlib v4.24.0을 사용합니다. [감사 파일](lean/Audit.lean)에서 정리의 정확한 명제와 공리를 출력하고, [검사기](lean/Replay.lean)가 신뢰 수준 0의 빈 커널 환경에서 [대상 12개](lean/targets.txt)와 그 의존성을 포함한 선언 5,977개를 재검사합니다. 허용한 공리는 `propext`, `Classical.choice`, `Quot.sound`입니다. [실행 기록](verification.txt)에서 결과를 확인할 수 있습니다. 수치 실험이나 외부 항등식을 가정으로 사용하지 않습니다.

arXiv용 ZIP에는 `proof.tex` 한 파일이 있습니다. pdfLaTeX로 세 차례 컴파일하면 본문과 참고문헌이 완성됩니다.

저자가 연구를 요청했고 OpenAI Codex가 저장소의 기존 검증 도구를 활용해 수학적 논증, 원고, Lean 증명과 검증 코드를 작성했습니다. 이 원고는 연구 초안입니다. 커널 검증만으로 최초성이나 독립적인 동료 심사가 성립하지는 않습니다.
