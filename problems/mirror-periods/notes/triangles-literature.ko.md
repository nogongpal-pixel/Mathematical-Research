# D022의 판본 및 후속 문헌 점검

**Model ID:** GPT-6 (exact ID unavailable)

1차 점검일은 2026-12-30 UTC다. 원문 대조와 정리별 적용 가능성은 같은 작성자의 검토다. 독립 심사나 전 세계 우선권 판정은 수행하지 않았다.

## 확인할 명제와 판본

Tim Gräfnitz, [*Smoothings from zero mutable Laurent polynomials via log resolutions and divisorial extractions*](https://arxiv.org/abs/2503.18661v1), 2025-03-24, arXiv:2503.18661v1, [DOI](https://doi.org/10.48550/arXiv.2503.18661). 조회 시 버전별 메타데이터와 비고정 초록 페이지가 모두 v1이었다. 제목·저자, PDF의 버전 스탬프와 날짜, PDF 8–9, 14–16, 22의 정의 및 추측을 확인했다. 표제와 정의에 인쇄된 판이 [6번째 원고](../paper/triangles.pdf)의 기준이다. PDF SHA-256은 3e3210929baf22630c17545caceed084d7938b9151e8f74fe5b0c40c4039ae83 이다.

* PDF 8–9 정의 1.10–1.12, 14 보조정리 1.22, 15 정의 1.24–1.26의 단계 분할과 켤레분할을 어떤 방향으로 쓰는지 확인했다. PDF 19 명제 1.39는 그 하한으로 행별 다항식 모양을 제한한다. PDF 16 그림 10은 (4,5)의 쌍대 분할 $(3,1),(3,1,1)$에서 실제 제약의 모순을 보여 준다. 그 쌍은 합의 최댓값 제약에 걸려 정의 1.30에 들어가지 않는다.
* PDF 16 추측 1.32의 과제는 서로소 변을 가진 직각삼각형에서 정의 1.30의 세 부등식과 한 등식을 만족하는 분할쌍을 모두 실현할 수 있는지다. PDF 18 명제 1.36은 특정 삼각형 변형의 분할 작용이지만 허용되지 않는 출발쌍을 배제하는 데 적용을 가정하지 않았다. PDF 18–21은 특정 작은 변과 차이가 1인 족의 계산을 제시한다.
* PDF 22 추측 1.46은 첫 변 또는 두 변의 차가 고정된 경우 분할쌍 개수의 궁극적 주기성이다. 표 2는 문제 제기의 동기다. 등식의 필수 가정으로 삼지 않았다.
* 이 주장을 푸는 데 인접 논문의 정리는 사용하지 않았다. 다른 원고에서 같은 조건과 결론이 입증됐는지, 원문의 기하적 결론과 혼동할 우려가 있는지를 별도로 조사했다.

## 검색한 범위

* arXiv 메타데이터에서 처음 확보된 고유 문헌 7,507건에 대해 제목·초록·저자에서 영문 표기 zero mutable, zero-mutable, ZMLP, rectangular triangle, Gräfnitz, Graefnitz를 찾았다. 같은 프로젝트에서 보유한 추출문에서도 제목 표기와 2503.18661을 찾았다.
* 별도 arXiv 질의 (all:"zero mutable" OR all:"zero-mutable" OR all:ZMLP OR au:Graefnitz OR all:"divisorial extractions")에서 13개, (au:Filip_M OR au:Petracci OR au:Corti_A OR all:"non-isolated Gorenstein" OR all:"mutable Laurent polynomials" OR all:"toric singularities")에서 153개가 반환됐다. 합집합은 판본 포함 ID 165개다. 제목·초록으로 좁힌 뒤 아래 원문을 확인했다.
* Crossref의 query.bibliographic에 zero mutable Laurent polynomials, Gräfnitz ZMLP, rectangular triangles partitions ZMLP를 넣고 각 상위 20개까지(20, 7, 20개) 제목을 확인했다. 관련 표제에 Maximally Mutable Laurent Polynomials가 있으나 다른 조건의 다항식 연구다. zbMATH에서 "zero mutable", "2503.18661"은 각각 원문 1개, "rectangular triangles"는 28개로 별개 주제였다. "divisibility steps"는 HTTP 404였다. DataCite의 titles.title:"zero mutable"은 원문 1개였다.
* [저자 논문 목록](https://timgraefnitz.com/#research)에 원문과 로그 해소 선행 연구가 올라와 있었다. 공개 [tomjerry.sage](https://timgraefnitz.com/tomjerry.sage)는 정수 분할을 열거하고 세 최댓값 부등식 및 제곱합을 검사한다. 작은 범위의 코드와 아래 수학적 전칭 결론은 적용 범위가 다르다. 원격 코드를 실행하지 않았다.
* [OpenAlex W6929320576](https://openalex.org/W6929320576)은 인용 3건(2025년 1, 2026년 2)을 표시했다. OpenCitations와 OpenAIRE 및 DataCite에서 조회한 arXiv DOI의 인용 수는 0이었다. 공급자마다 색인 범위가 다르다. Semantic Scholar와 OpenAlex 검색 엔드포인트는 첫 시도에 429였다. OpenAlex의 관련 문헌 9건에서 참고문헌과 겹치지 않는 7개의 개별 메타데이터를 조회해 [W7119477694](https://openalex.org/W7119477694)가 원문을 인용한다는 것을 확인했다.

## 후보 대조

| 출처 | 대조한 위치와 결과 | 분할쌍 문제와의 관계 |
|---|---|---|
| Corti–Filip–Petracci, [2006.16885v2](https://arxiv.org/abs/2006.16885v2) | PDF 5 추측 A가 뉴턴 다각형이 정해진 0-mutable 다항식과 평활화 성분의 전단사를 예측한다. | 다항식과 수치 분할쌍의 전단사는 이 추측에 포함되지 않는다. |
| Corti–Gräfnitz–Ruddat, [2503.11610v1](https://arxiv.org/abs/2503.11610v1) | PDF 6 추측 18은 0-mutable 로그 자료에 대해 사영적 로그 크레판트 해소를 예측한다. | 로그 자료를 주어진 입력으로 삼는다. 분할쌍에서 시작해 존재를 도출하는 명제까지 가지 않는다. |
| [2006.12960v3](https://arxiv.org/abs/2006.12960v3) | PDF 2 정리 1.1은 허용하는 한 방향의 차수에서 축약한 최소 보편 변형의 기약 성분을 최대 Minkowski 분해와 연결한다. | 분해 자료와 정의 1.30 사이의 식별을 제공하지 않는다. |
| Matej Filip, [2504.04486v2](https://arxiv.org/abs/2504.04486v2), 2025-09-12 | PDF 2의 [Gr25]가 D022를 직접 인용한다. PDF 4 정리 1.1과 44 따름정리 8.2는 주어진 다항식을 입력으로 형식적 변형을 구성한다. PDF 45 추측 8.6은 쌍의 변형 성분에 관한 일반화다. | 정의 1.30에서 출발한 다항식 존재성, 두 개수의 주기성, 무한 반례족의 장애물에 대한 명제를 확인하지 못했다. [출판본](https://doi.org/10.1016/j.aim.2025.110775)의 식별자는 확인했고 본문 대조는 공개 arXiv v2를 사용했다. |
| [2606.16829v2](https://arxiv.org/abs/2606.16829v2), [2611.15330v1](https://arxiv.org/abs/2611.15330v1), [2105.02307v2](https://arxiv.org/abs/2105.02307v2) | 각각 PDF 3의 Stanley–Reisner 환 국소화, PDF 2의 K-안정 파노 변형 장애, PDF 1의 K-모듈라이 매장점이 주제다. | 저자 또는 인접 주제로 걸린 결과다. 해당 분할쌍의 수치 등식에 적용하는 일치 명제를 찾지 못했다. |

## 점검 당시 판정

원문의 추측 위치는 확인됐다. 두 번째 검색 경로는 저자 공개 목록과 인용·관련 문헌 대조를 이용했다. 검색한 메타데이터의 누락, 판본 간 변경, 인용 색인의 불완전성, 비공개·비영어 자료 및 다른 용어로 알려진 결과와의 중복 가능성은 남는다. 특히 외부 검색에서 같은 결론을 찾지 못한 사실만으로 현시점의 미해결 상태나 우선권을 선언하지 않는다.

## 인용 목록 재조회

2026-12-30 23:47 UTC에 [OpenAlex의 직접 인용 목록](https://api.openalex.org/works?filter=cites:W6929320576)을 다시 조회해 3건을 모두 식별했다. 위의 Filip 논문 외 두 편의 대응 판본을 확인했다.

* Anna-Maria Raukh, [2506.04094v1](https://arxiv.org/pdf/2506.04094v1), PDF 1, 13의 [Grä25]는 가중 사영공간의 초곡면 코호몰로지 연구 배경에서 D022를 인용한다.
* Simon Felten–Matthias Zach, [2611.19580v1](https://arxiv.org/pdf/2611.19580v1#page=9), PDF 9–10 §1.9와 PDF 55의 [35]는 가약인 토릭 파노 스킴의 평활화 전략과 진행 중인 연구를 설명한다. PDF 10의 구성에는 다면체와 추가 자료의 조건이 붙는다.
* [OpenAlex에서 "zero mutable" partitions를 검색한 11건](https://api.openalex.org/works?search=%22zero%20mutable%22%20partitions&per_page=30) 중 [Oberwolfach Report 19/2025](https://publications.mfo.de/bitstream/mfo/4332/1/OWR_2025_19.pdf#page=15), PDF 15–18, 인쇄 897–900, Alessio Corti의 공동연구 강연록을 확인했다. PDF 17의 추측은 0-변이 가능 로그 구조가 주어졌을 때 로그 해소의 존재성에 관한 것이다.

이들에선 정의 1.30의 수치 분할쌍과 추측 1.32 또는 추측 1.46의 결론을 증명하거나 반증하는 주장을 확인하지 못했다. 원문의 [PDF 16](https://arxiv.org/pdf/2503.18661v1#page=16)과 [PDF 22](https://arxiv.org/pdf/2503.18661v1#page=22)를 직접 대조하는 것이 회수한 자료를 읽는 출발점이다.
