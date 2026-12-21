# Cyclotomic congruences, prime-power truncations and colored harmonic sums

**Model ID:** GPT-6 (exact ID unavailable)

저자가 연구를 요청했고 OpenAI Codex가 수학적 논증, 영문 원고, Lean 코드와 검산 자료를 작성했습니다. 외부 심사, 우선권 확인, 공개 제출을 마친 원고가 아닙니다.

## 읽는 순서

1. `paper/main.pdf`의 정리와 7절을 함께 읽어 주세요. 절마다 기호를 새로 정의합니다.
2. `lean/README.md`에 정리별 가정과 명령어가 있습니다. `lean/verification.txt`는 검사한 타입, 사용 공리, 커널 재검사 결과와 소스 해시를 담습니다.
3. `check/checks.txt`에 별도 검산 기록이 있습니다. `check/weight4/w4cert.json`은 가중치 4의 세 정수 선형결합을 지정합니다.

| 대상 | 결과와 한계 |
| --- | --- |
| Ni 추측 3.1 | 요구된 모든 n 및 n ≡ 1 (mod 4)의 확장 공식을 Lean으로 검증했습니다. |
| Guo–Schlosser 추측 3 | 기약분자 기준에서 n=12, 27의 두 상한 모두 반례입니다. 별도의 원시근 네제곱 정리는 구체적인 국소환 구성 등을 제외한 단계까지 검증했습니다. |
| Jha §10 (4) | VII, VIII, IX의 일반 증명을 수록했습니다. 유한합 변환은 완전히 검증했고, 모든 r로 가는 귀납은 일부 항별 조건, 조화합, 기초 합동식 등을 가정합니다. |
| Jha §10 (3) | 가중치 3의 생략된 기호를 Z₂(1), Z₃(1)로 해석해 p>7에서 완전히 검증했습니다. 가중치 4에서는 모든 소수 p>5에 대해 증명에 필요한 출발식과 세 합동식을 Lean으로 증명했습니다. 240열 사영 행렬의 랭크 변화도 유리수체와 각 소수체에서 검증했습니다. 이중합은 46에서 47로, 삼중합은 189에서 191로 늘어납니다. 보조 변수를 포함한 373열의 랭크와 특정 소행렬식은 Python으로 검산했습니다. Jha가 개별 식을 싣지 않아 일대일 대조는 할 수 없습니다. |

## 재현

압축을 푼 폴더에서 파일을 확인합니다.

```sh
sha256sum -c SHA256SUMS.txt
```

영문 원고는 그림이나 BibTeX 없이 단일 소스로 컴파일됩니다. TeX Live와 Latin Modern 글꼴을 사용합니다.

```sh
cd paper
export SOURCE_DATE_EPOCH=1797782400 FORCE_SOURCE_DATE=1
for pass in 1 2 3; do pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex || exit 1; done
cd ..
```

elan, Git, Bash를 설치한 다음 아래 명령으로 검증할 수 있습니다. 최초 실행은 Mathlib을 다운로드합니다.

```sh
cd lean
lake exe cache get
bash check.sh
cd ..
```

추가 검산에는 Python 3.10 이상과 SymPy 1.14.0을 권장합니다. 가중치 4의 유리수 소거 자체에는 Python 표준 라이브러리만 사용합니다.

```sh
bash check/run.sh
python3 -B check/weight4/export_semantic.py --check
```

마지막 명령은 Lean을 빌드한 뒤 373개 열의 대응을 확인합니다. 유한 범위의 예제 검산은 일반 명제의 증명과 별도입니다. 산술 증명서와 행렬 구성은 `check/weight4/README.md`에 설명했습니다.
