# Mathematical Research · 수학 연구 자료

[English](README.md) · [검증 방법](problems/README.md) · [원고별 다운로드](downloads/README.md)

정수론, 초기하급수, Lean 4 형식 증명

## 문제별 목차

문제 이름을 누르면 명제와 증명 방법, 출처, Lean 정리로 이동합니다. 각 PDF는 아래 두 원고에서 해당 문제의 증명을 따로 읽을 수 있게 편집한 자료입니다. ZIP에는 PDF, LaTeX, 개별 Lean 프로젝트와 검증 기록이 들어 있습니다.

| 문제 | 핵심 결과 | Lean 검증 | 자료 |
| --- | --- | --- | --- |
| [Jha 추측 9.5](problems/jha-9-5/) | 소수에 대한 유한합의 합동식 | [전체](problems/jha-9-5/verification.txt) | [PDF](problems/jha-9-5/proof.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/jha-9-5/jha-9-5.zip) |
| [Jha 식 (9)](problems/jha-equation-9/) | 무한급수의 수렴과 합 | [전체](problems/jha-equation-9/verification.txt) | [PDF](problems/jha-equation-9/proof.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/jha-equation-9/jha-equation-9.zip) |
| [Jha §10 (3) 가중치 3](problems/jha-weight-three/) | 레벨 4의 이중 조화합 관계식 ($p>7$, $p\equiv3\pmod4$) | [전체](problems/jha-weight-three/verification.txt) | [PDF](problems/jha-weight-three/proof.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/jha-weight-three/jha-weight-three.zip) |
| [Jha §10 (3) 가중치 4](problems/jha-weight-four/) | 출발식을 가정한 이중합 한 식과 삼중합 두 식 | [부분](problems/jha-weight-four/verification.txt) | [PDF](problems/jha-weight-four/proof.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/jha-weight-four/jha-weight-four.zip) |
| [Jha §10 (4) 소수 거듭제곱](problems/jha-prime-powers/) | Guillera 급수 VII·VIII·IX의 절단합 | [부분](problems/jha-prime-powers/verification.txt) | [PDF](problems/jha-prime-powers/proof.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/jha-prime-powers/jha-prime-powers.zip) |
| [Ni 추측 3.1](problems/ni-3-1/) | Appell 이중합의 원분다항식 제곱 합동식 | [전체](problems/ni-3-1/verification.txt) | [PDF](problems/ni-3-1/proof.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/ni-3-1/ni-3-1.zip) |
| [Guo–Schlosser 추측 3](problems/guo-schlosser-3/) | 두 상한에 대한 반례 ($n=12,27$) | [반례 검증](problems/guo-schlosser-3/verification.txt) | [PDF](problems/guo-schlosser-3/proof.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/guo-schlosser-3/guo-schlosser-3.zip) |
| [Guo–Schlosser 원시근 정리](problems/guo-schlosser-fourth-power/) | 원분다항식 네제곱에 대한 합동식 | [부분](problems/guo-schlosser-fourth-power/verification.txt) | [PDF](problems/guo-schlosser-fourth-power/proof.pdf) · [ZIP](https://github.com/nogongpal-pixel/Mathematical-Research/raw/main/problems/guo-schlosser-fourth-power/guo-schlosser-fourth-power.zip) |

**전체**는 명시된 조건에서 핵심 명제를 검증했다는 뜻입니다. **부분**은 원고나 별도 계산에 남아 있는 수학적 가정을 사용했다는 뜻입니다. 검증 열을 누르면 정리의 정확한 타입과 가정을 볼 수 있습니다.

Guo–Schlosser의 두 항목은 서로 다른 인수를 다룹니다. 합성수 $n$에서는 원시근에서 원분다항식의 네제곱으로 나누어떨어져도 추가 인수 $[n]$에 대한 조건이 깨질 수 있습니다.

## 원고 전체

- **A · Jha의 π⁴ 급수와 유한합 합동식** — [PDF](paper/jha-equation-9.pdf) · [LaTeX](paper/main.tex) · [Lean](lean/) · [두 번째 증명 검산](secondary/)
- **B · 원분다항식 합동식, 소수 거듭제곱 절단합과 조화합** — [PDF](finite-congruences/paper/main.pdf) · [LaTeX](finite-congruences/paper/main.tex) · [Lean](finite-congruences/lean/) · [별도 검산](finite-congruences/check/)

## 한 문제만 다시 검증하기

문제별 ZIP을 풀고 Git, Bash, [elan](https://github.com/leanprover/elan)을 설치한 뒤 압축을 푼 폴더에서 실행합니다.

~~~sh
(cd lean && lake exe cache get)
bash check.sh
~~~

저장소 전체를 복제한 경우 각 문제 페이지의 명령을 사용합니다. 두 프로젝트는 Lean과 Mathlib 4.24.0을 사용합니다.

저자의 요청으로 OpenAI Codex가 수학적 논증, 논문, Lean 증명과 검증 스크립트를 작성했습니다. 두 원고와 발췌본은 연구 초안입니다. 커널 검증이 독립적인 동료 심사나 우선권을 보증하지는 않습니다.
