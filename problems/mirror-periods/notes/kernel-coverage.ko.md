# 여섯 원고의 Lean 커널 검증 범위

**Model ID:** GPT-6 (exact ID unavailable)

이 기록은 [여섯 원고](../README.ko.md)에 대응하는 **중간 검증본**을 설명한다. 원고의 마지막 절과 초기 검토 기록은 작성 당시의 상태를 담고 있다. 확장된 증명은 아래 파일에서 확인할 수 있다. 정리 이름은 공통 접두사 `MirrorPeriods.`를 생략했다.

## 검증 결과

[검증 요약](../lean/audit/status.txt) · [모듈별 내역](../lean/audit/coverage.tsv) · [전체 선언과 공리](../lean/audit/discover.log) · [공개 정리](../lean/audit/theorems.txt) · [소스 해시](../lean/audit/sources.sha256)

| 구분 | 수 |
|---|---:|
| 프로젝트 모듈 | 249 |
| 모듈에 나타난 선언 | 5,596 |
| 같은 이름, 타입, 증명으로 반복되는 정리 | 6 |
| 컴파일러가 만든 재귀 실행용 보조 정의 | 15 |
| 중복을 제외한 커널 검증 대상 | 5,575 |
| 그중 공개 정리 | 3,021 |
| 그중 비공개 정리 | 1,159 |
| 그중 내부 정리 | 204 |
| 의존성을 포함해 내보낸 전체 선언 | 67,581 |

정리 수에는 Lean이 자동 생성한 보조정리와 계산 규칙이 포함된다. 하나의 수학 정리가 여러 Lean 선언에 걸쳐 있을 수 있다. 컴파일러가 만든 `_unsafe_rec` 정의는 같은 타입의 논리적 원본을 확인한 뒤 대상에서 제외한다. 논리적 원본은 검사한다. 실제 내보낸 선언 중 `partial` 또는 `unsafe`가 있거나 인벤토리와 선언 종류가 다르면 검증에 실패한다.

[Lean 4.35.0 기본 커널](../lean/audit/kernel.log)이 빈 환경에서 증명과 의존성을 다시 받아들였다. [leanchecker-paranoid](../lean/audit/paranoid.log)와 [nanoda](../lean/audit/nanoda.log)도 같은 내보내기를 통과했다. 검출된 공리는 `propext`, `Classical.choice`, `Quot.sound` 세 가지다. `sorryAx`, 프로젝트가 추가한 공리, 외부 실행 결과의 정확성을 가정하는 공리는 허용하지 않는다.

## 원고별 확인 지점

| 원고 | 확인할 명제와 소스 |
|---|---|
| MP-01 거울사상 | [기존 정수성](../lean/MirrorPeriods/Integrality.lean)에 더해 [`Rows.array_integrality`, `Rows.coordinate_taylor`](../lean/MirrorPeriods/Absolute/Convolution.lean)가 정수 지수 배열에서 로그를 결정하는 식, 지수화, 좌표 이동을 다룬다. [`AS.original_6_3`](../lean/MirrorPeriods/Absolute/Compatibility.lean)는 원래 음수 지지 조건과 곱 인자를 사용한 계수식에 적용된다. [`BS.negative_true`, `BS.negative_coordinate`](../lean/MirrorPeriods/Absolute/Box.lean)에서 부호 반례를 확인할 수 있다. |
| MP-02 같은 주기 | [`Walk.families`](../lean/MirrorPeriods/Walk/Conclusion.lean)는 도달 가능성, 두 종류의 보행, 모든 시간의 귀환확률, 아핀 동치에 따른 구분을 묶는다. [경로의 유한합](../lean/MirrorPeriods/Walk/Paths.lean)으로 귀환확률을 계산한다. |
| MP-03 하우스도르프 모멘트 | [`Moments.kr_signs`](../lean/MirrorPeriods/Moments/Signs.lean)와 [`Moments.hausdorff_criterion`](../lean/MirrorPeriods/MomentsExtra/Measure.lean)을 확인할 수 있다. 실수 매개변수의 [`UnitParams.sharp`](../lean/MirrorPeriods/MomentsExtra/NegativeAxis.lean)는 지수 범위가 정확히 $[0,1]$임을 보인다. [열린 구간의 확률측도](../lean/MirrorPeriods/MomentsExtra/Support.lean)와 [`UnitParams.q_univalent`](../lean/MirrorPeriods/MomentsExtra/Sector.lean)도 검사했다. |
| MP-04 칼라비–야우 지수 | [약분한 위수](../lean/MirrorPeriods/Index/Charges.lean), [극한](../lean/MirrorPeriods/Index/IndexLimit.lean), [정량 추정](../lean/MirrorPeriods/IndexExtra/Quantitative.lean)과 [`Index.volume_pullback`](../lean/MirrorPeriods/IndexExtra/Volume.lean)을 확인할 수 있다. 마지막 정리는 원뿔에서 오일러 방향을 나눈 접공간 위 체적 형식의 변환을 계산한다. |
| MP-05 선셋 적분 | [`Sunset.mirrorInverse_radius`와 `any_inverse_radius`](../lean/MirrorPeriods/SunsetExtra/Radius.lean)가 역함수의 테일러 반경을 구한다. [경계 특이점](../lean/MirrorPeriods/SunsetExtra/Singularity.lean), [`Sunset.dimension_expansion`](../lean/MirrorPeriods/SunsetExtra/Dimension.lean), [오차항 전달](../lean/MirrorPeriods/SunsetExtra/Transfer.lean)까지 포함한다. |
| MP-06 격자 삼각형 | [수치 주기](../lean/MirrorPeriods/Triangles/Diagonal.lean), [최적성](../lean/MirrorPeriods/Triangles/Sharp.lean), [다항식 장애](../lean/MirrorPeriods/Triangles/Obstruction.lean)에 더해 [`Triangles.Bounds.log_count_theta`](../lean/MirrorPeriods/TrianglesExtra/Colors.lean)가 $\log C(a,2a+1)=\Theta(\sqrt a)$를 보인다. |

### 해석상의 한계

이번 검사는 각 파일에서 명시된 가정 아래의 형식 명제에 적용된다. 이 중간본은 MP-03의 밀도와 임의 차수 소행렬식, MP-04의 전역 기하학적 내림, MP-05의 모든 후손 급수에 대한 비소거와 부호, MP-06의 실제 영가변 다항식 분류까지 모두 검증했다는 주장을 담지 않는다. [구간 계산 자료](../checks/sunset/README.md)는 따로 보존한다. 문헌 해석, 우선권과 연구의 독창성은 커널의 검사 대상 밖이다.

## 재현

저장소 루트에서 아래 명령을 실행한다. Lean 도구 버전과 mathlib 커밋은 고정되어 있다.

```sh
cd problems/mirror-periods/lean
python3 -m unittest scripts.test_kernel_audit
bash verify.sh
bash crosscheck.sh
```

`verify.sh`는 공개 정리마다 `#print axioms`도 실행한다. 모든 모듈에서 비공개 선언을 포함한 전체 목록을 읽고 각 이름을 문자열 조각과 숫자 조각으로 구분해 내보낸 파일과 대조한다. `bash verify.sh --modules`를 사용하면 모듈별 재검사도 추가한다. 내보낸 파일이 함께 있을 때는 `bash verify.sh --replay`로 소스와 내보내기의 해시를 확인하고 mathlib을 다시 빌드하지 않고도 기본 커널 검사를 반복할 수 있다.
