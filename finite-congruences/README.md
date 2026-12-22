# Cyclotomic congruences, prime-power truncations and colored harmonic sums

**Model ID:** GPT-6 (exact ID unavailable)

저자가 연구를 요청했고 OpenAI Codex가 수학적 논증, 영문 원고, Lean 코드와 검산 자료를 작성했습니다. 공개 연구 초안이며 독립적인 동료 심사와 우선권 확인은 별도로 필요합니다.

## 읽는 순서

1. `paper/main.pdf`의 정리와 7절을 함께 읽어 주세요. 절마다 기호를 새로 정의합니다.
2. `lean/README.md`에 정리별 가정과 명령어가 있습니다. `lean/verification.txt`는 검사한 타입, 사용 공리, 커널 재검사 결과를 담습니다. 소스 해시는 별도 파일 `SHA256SUMS.txt`에 있습니다.
3. `check/checks.txt`에 별도 검산 기록이 있습니다. `check/weight4/w4cert.json`은 가중치 4의 세 정수 선형결합을 지정합니다.

| 대상 | 결과와 한계 |
| --- | --- |
| Ni 추측 3.1 | 요구된 모든 n 및 n ≡ 1 (mod 4)의 확장 공식을 Lean으로 검증했습니다. |
| Guo–Schlosser 원시근 정리 | 두 상한 모두에서 기약분자가 원분다항식의 네제곱으로 나누어떨어짐을 증명했습니다. 추측 1과 2의 두 번째 경우와 $n=p$가 소수일 때의 $q=1$ 특수화도 Lean으로 검증했습니다. [최종 정리](lean/Four/GSMain.lean) |
| Guo–Schlosser 추측 3 | $n=12,27$에서는 두 상한 모두 $[n]$이 기약분자를 나누지 못합니다. 따라서 이 두 값은 법 $[n]\Phi_n(q)^3$을 제시한 추측 3의 반례입니다. |
| Jha §10 (4) | 모든 소수 $p>5$와 $r\ge1$에 대해 VII·VIII·IX의 합동식을 법 $p^{2r+4}$에서 검증했습니다. 원문이 물은 VII와 동반 결과 VIII·IX 모두 소수 단계의 베르누이 계수부터 거듭제곱 단계까지 Lean으로 증명했습니다. [최종 정리와 검증 기록](https://github.com/nogongpal-pixel/Mathematical-Research/tree/main/problems/jha-prime-powers) |
| Jha §10 (3) | 가중치 3의 생략된 기호를 Z₂(1), Z₃(1)로 해석해 $p>7$, $p\equiv3\pmod4$에서 검증했습니다. 가중치 4에서는 모든 소수 p>5에 대해 증명에 필요한 출발식과 세 합동식을 Lean으로 증명했습니다. 240열 사영 행렬의 랭크 변화도 유리수체와 각 소수체에서 검증했습니다. 이중합은 46에서 47로, 삼중합은 189에서 191로 늘어납니다. 보조 변수를 포함한 373열의 랭크와 특정 소행렬식은 Python으로 검산했습니다. Jha가 개별 식을 싣지 않아 일대일 대조는 할 수 없습니다. |

## 선행 연구와 비교

- **§2** · [Liu의 소수 합동식](https://doi.org/10.4064/cm7462-11-2018)과 [Ni의 추측 3.1](https://arxiv.org/pdf/2607.04583v2#page=13)을 구분합니다. 추측의 대상은 $n\equiv3\pmod4$이며 정리 2.1은 다른 홀수 잉여류도 포함합니다.
- **§3** · 소수의 경우 $d=5$는 [Guo–Liu–Schlosser](https://arxiv.org/pdf/2012.13672v1#page=2)와 [Wang](https://arxiv.org/pdf/2306.02635v1#page=3), $d=7,r=1$은 [Jha](https://doi.org/10.5281/zenodo.22761347)의 결과와 비교합니다. 원시근 가분성과 합성수의 추가 인수는 서로 다른 조건입니다.
- **§4** · VII에 대한 [Jha의 후속 정리 B](https://doi.org/10.5281/zenodo.24817103)를 $N=p^r$에서 특수화하여 얻는 $p^{2r+3}$과 세 급수의 $p^{2r+4}$ 결과를 비교합니다.
- **§5.3** · [Singer–Zhao의 2015년 공개본 16쪽](https://arxiv.org/pdf/1512.03691v1#page=16)에 수치로 제시된 식을 $i^2=-1$인 성분에서 평가합니다. 정리 5.1의 좌변과 우변의 차를 $\Delta$라 하면 원문의 차는 $576(1-i)\Delta$입니다. [검산 코드](check/singer_jha.py)는 304개 행 중 독립인 110개를 선택하고, 두 정수 선형결합을 115개 열 전체에서 대조합니다. [Lean](lean/Four/SZMain.lean)은 두 결합에 실제로 쓰인 108개 관계식을 유한합에서 증명하고, 두 식의 동치와 원시 성분의 등식을 검증합니다. [유한체에서의 존재 증명](lean/Four/SZField.lean)과 [$p=7$의 별도 식](lean/Four/SZDelta.lean)도 포함합니다. 소행렬식은 Python에서 검산합니다.
- **§6** · 명시한 240열 행렬에서 랭크 증가를 보입니다. 원문이 개별적으로 명시하지 않은 세 식과의 동일성은 주장하지 않습니다.

## 재현

압축을 푼 폴더에서 파일을 확인합니다.

```sh
sha256sum -c SHA256SUMS.txt
```

영문 원고는 그림이나 BibTeX 없이 단일 소스로 컴파일됩니다. TeX Live와 Latin Modern 글꼴을 사용합니다.

```sh
cd paper
export SOURCE_DATE_EPOCH=1797897600 FORCE_SOURCE_DATE=1 TZ=UTC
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

4절의 소수 거듭제곱 전체 증명은 전용 Lean 프로젝트에 있습니다. 전체 ZIP을 푼 폴더에서는 다음 명령을 실행하세요.

~~~sh
cd lean/prime-powers
lake exe cache get
bash check.sh
cd ../..
~~~

GitHub 저장소를 복제했다면 저장소 루트의 [문제별 재현 안내](https://github.com/nogongpal-pixel/Mathematical-Research/tree/main/problems/jha-prime-powers#kernel-verification)를 따르세요. 논문 B의 문제별 검증 목록 여섯 개에서 총 41개의 정리와 보조정리를 확인할 수 있습니다.

추가 검산에는 Python 3.10 이상과 SymPy 1.14.0을 권장합니다. 가중치 4의 유리수 소거 자체에는 Python 표준 라이브러리만 사용합니다.

```sh
python3 -B check/export_singer.py --check
bash check/run.sh
python3 -B check/weight4/export_semantic.py --check
```

마지막 명령은 Lean을 빌드한 뒤 373개 열의 대응을 확인합니다. 유한 범위의 예제 검산은 일반 명제의 증명과 별도입니다. 산술 증명서와 행렬 구성은 `check/weight4/README.md`에 설명했습니다.
