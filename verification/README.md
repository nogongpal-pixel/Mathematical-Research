# Lean kernel replay for all twelve projects

[문제별 목록](../README.ko.md) · [Problem index](../README.md) · [Audits by problem](../problems/)

원고 11편의 문제별 검증 목록에 있는 **선언 185개**와 원고 B의 추가 선언 20개를 신뢰 수준 0의 빈 커널에서 재검증했습니다. 이 수에는 보조정리와 정의가 포함됩니다. 가중치 3의 [검증 기록](../problems/jha-weight-three/verification.txt)은 8개 정리와 그 의존 선언을 다룹니다. 갈고리 부등식은 두 극한을 각각 가정하며, Lang VI에서 검증한 범위는 유한 유리수 계산입니다. [Kalita–Saikia 추측 6.1](../problems/kalita-saikia-6-1/)에서는 원 논문의 생성함수 식 (1.1)부터 두 주장과 강화 정리까지 검증했습니다. [Maity–Saikia–Talukdar 추측 8.7](../problems/maity-saikia-talukdar-8-7/)은 원문의 오버파티션 정의부터 세 수열 전체의 512 배수성까지 검증했습니다. [Andrews–Chan–Kim–Osburn 식 (4.5)](../problems/acko-4-5/README.ko.md)는 두 생성함수의 계수에서 출발해 $k\ge1$, $n\ge0$에서 부등식을 증명하고, 등호의 필요충분조건이 $n<2k-1$임을 보였습니다.

The 18 results in eleven manuscripts have **185 distinct problem targets**. The joint finite-congruence audit adds 20 other targets, for 205 distinct declarations including auxiliary statements and a definition. Each problem can require several declarations. All use Lean 4.24.0 (commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`) and Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.

## Scope and counts

The **closure** counts declarations needed for the selected targets, including imported mathematics. Each closure starts with `mkEmptyEnvironment 0`. The checker reconstructs equality, installs Lean's primitive quotients and replays the declarations in module order. It checks types and level parameters across the closure and compares each target's type and proof or definition to its input. The only axioms permitted are `propext`, `Classical.choice` and `Quot.sound`. Closures overlap.

| Project | Targets | Closure | Record |
| --- | ---: | ---: | --- |
| Jha (9) and 9.5 | 1 + 1 | 47,435 and 14,662 | [jha](records/jha.txt) |
| Finite congruences | 55 | 34,804 | [four](../finite-congruences/lean/verification.txt) |
| Jha prime powers | 6 | 22,054 | [powers](records/powers.txt) |
| Dousse–Kim 4.4 | 1 | 7,928 | [dk44](records/dk44.txt) |
| Dousse–Kim 7.2 | 16 | 41,260 | [dk72](records/dk72.txt) |
| Hook bias | 8 | 17,371 | [hook](records/hook.txt) |
| Lang VI | 12 | 2,511 | [lang](records/lang.txt) |
| A₃ symbols | 15 | 16,457 | [a3](records/a3.txt) |
| Ladder box | 4 | 55,697 | [ladder](records/ladder.txt) |
| Kalita–Saikia 6.1 | 17 | 8,978 | [ks](../problems/kalita-saikia-6-1/verification.txt) |
| Maity–Saikia–Talukdar 8.7 | 57 | 18,711 | [mst87](../problems/maity-saikia-talukdar-8-7/verification.txt) |
| Andrews–Chan–Kim–Osburn (4.5) | 12 | 5,977 | [acko](../problems/acko-4-5/verification.txt) |

The 55 [joint targets](../finite-congruences/lean/targets.txt) include 35 from five problem editions and 20 further statements. The six prime-power targets are in their own project. Within the 35, the [weight-three audit](../problems/jha-weight-three/verification.txt) covers eight statements and a closure of 22,989 declarations. The [comparison](../finite-congruences/lean/Four/SZMain.lean) uses two kernel-checked integer combinations and 108 finite-sum relations. The [finite-field theorem](../finite-congruences/lean/Four/SZField.lean) proves existence of a primitive fourth root satisfying the identity. The supplementary Python minor computation is outside Lean.

Lang, A₃ and Ladder Box each include two checks. Their project checkers replay all local declarations over the imported dependencies, respectively 51 in 3 modules, 730 in 26 modules and 3,977 in 153 modules. [TrustZero.lean](TrustZero.lean) also replays the selected [Lang](lang.targets), [A₃](a3.targets) and [Ladder Box](ladder.targets) closures from an empty kernel. This checker adapts the Dousse–Kim 7.2 replay to support definitions as well as theorems. `A3.symbolEquiv` is a definition.

## Reading the statements

* [Andrews–Chan–Kim–Osburn (4.5)](../problems/acko-4-5/lean/ACKO.lean) compares the coefficients of the [two defining series](../problems/acko-4-5/lean/ACKO/Bridge.lean). The proof uses [finite telescoping identities](../problems/acko-4-5/lean/ACKO/Step.lean) and [Gaussian binomial coefficients](../problems/acko-4-5/lean/ACKO/Positive.lean). Both coefficients vanish below $2k-1$. From that degree onward the first is strictly larger. The [separate calculation](../problems/acko-4-5/check_strings.py) for a rule that applies coincident exclusions only once is outside the Lean theorem.
* [Maity–Saikia–Talukdar 8.7](../problems/maity-saikia-talukdar-8-7/lean/MST87/Count.lean) proves divisibility by 512 for the cardinalities of the three families of restricted overpartitions. The [first replay](../problems/maity-saikia-talukdar-8-7/theorem-only.txt) checked three results about coefficients. The [full replay](../problems/maity-saikia-talukdar-8-7/kernel-raw.txt) includes these results and the equivalence with the [original counting definition](../problems/maity-saikia-talukdar-8-7/lean/MST87/Original.lean). Its dependency check excludes the Radu criterion and the finite progression test.
* [Kalita–Saikia](../problems/kalita-saikia-6-1/lean/KS/Main.lean) defines $M_k(n)$ by the product in [equation (1.1)](https://arxiv.org/pdf/2612.30858v1#page=2). The proof verifies both congruences and their extensions. The identification with a signed count of tuples comes from the cited paper.
* Hook bias uses the hypotheses `RR_one` and `LG_one` in the last four results. The analytic proofs of the one-hook inputs are outside these Lean statements.
* Lang checks the finite rational certificate at order 12. The analytic derivation connecting the recurrences to the model remains in the paper.
* A₃ uses the normal-word proof. The paper's separate PBW argument is outside this replay.
* Ladder box starts with the positive Schwinger integral. The momentum-space derivation is outside this replay.
* Jha (9) checks the direct series proof. Jha 9.5 assumes a prime greater than five and proves the rational congruence modulo that prime. The stronger analytic corollary in the paper also uses an external reduction.

## Reproduction

The [source manifest](source.sha256) binds the project Lean sources, toolchains, Lake files, target lists and the two weight-three certificate scripts. The [record manifest](checksums.sha256) covers this directory. All runs used cached library dependencies. The finite-congruence project was rebuilt incrementally, and the weight-three ZIP was tested in a fresh project directory. The Kalita–Saikia proof was built from source in a fresh project directory. The Maity–Saikia–Talukdar project was rebuilt and audited after two documentation comments were revised. The Andrews–Chan–Kim–Osburn [build log](../problems/acko-4-5/verification.txt) includes compilation of the local KS and ACKO modules. For the other eight projects, source hashes and pinned dependency revisions were checked before reusing compiled imports and rerunning type checks and kernel replay. Records include the version, selected types and replay output. Timing and progress lines can vary.

From the repository root, the following commands check the files and compare the names and axiom lists in recorded output with the selected targets. They require Python 3 and GNU sha256sum. They do not run Lean.

```sh
sha256sum -c --quiet verification/source.sha256
(cd verification && sha256sum -c --quiet checksums.sha256)
python3 -B verification/check_records.py
```

To run the proofs, install Bash 4 or later, Git, elan and the pinned dependencies for each selected project. Run `lake exe cache get` in each project directory before the first build. The first command runs all twelve projects. The remaining commands select the finite congruences, their weight-three subset, Kalita–Saikia, Maity–Saikia–Talukdar and Andrews–Chan–Kim–Osburn, respectively.

```sh
bash verification/reproduce.sh "$PWD"
bash verification/reproduce.sh "$PWD" four
bash problems/check.sh jha-weight-three
bash verification/reproduce.sh "$PWD" ks
bash verification/reproduce.sh "$PWD" mst87
bash verification/reproduce.sh "$PWD" acko
```

Use the short record names in the table to select any combination of projects. The [script](reproduce.sh) builds project sources and replays the selected proofs. A fresh checkout avoids reusing project artifacts. Large builds and replays can require over 12 GB of RAM.
