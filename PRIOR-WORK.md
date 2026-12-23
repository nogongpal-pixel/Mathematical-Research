# 선행 연구와 증명 범위

[한국어 목차](README.ko.md) · [English](#english) · [원고별 다운로드](downloads/README.md)

원고 11편에 실린 18개 결과를 선행 문헌과 대조했다. 원고 A–H는 2026년 12월 22일, 원고 I와 K는 12월 23일에 조사했다. 원고 J는 추측이 실린 원문과 비교했다. 문제명을 누르면 해당 원고와 검증 기록이 나온다. 아래 표는 수학적 범위의 비교이며 발견이나 증명의 우선권을 확정하지 않는다.

| 문제 | 문헌에 있는 결과 | 이 저장소에서 다룬 범위 |
| --- | --- | --- |
| [A · Jha 식 (9)](problems/jha-equation-9/) | [Shalev 정리 3.1(ii)](https://arxiv.org/pdf/2610.04770v1#page=5)의 네 매개변수 항등식 | 이 항등식에서 로랑 계수를 추출하고 망원합으로 보정한다. 독립적인 WZ 증명을 Lean으로 검증했다. |
| [A · Jha 9.5](problems/jha-9-5/) | [Jha 정리 9.1(2)–(3)](https://doi.org/10.5281/zenodo.24769400)의 $p^8$ 합동식과 다음 자릿수의 환원 | 유한합의 소멸을 증명한다. Zhao 급수의 $p^9$ 따름정리에는 Jha의 환원도 필요하다. |
| [B · Ni 3.1](problems/ni-3-1/) | [Liu의 소수 특수화](https://doi.org/10.4064/cm7462-11-2018)와 [Ni 정리 1.2](https://arxiv.org/pdf/2607.04583v2#page=5)의 $\Phi_n$ 합동식 | $\Phi_n^2$에서 $n\equiv3\pmod4$인 추측을 다루고 $n\equiv1\pmod4$인 경우의 값도 구한다. |
| [B · Guo–Schlosser 추측 3](problems/guo-schlosser-3/) | [추측 3, 보조정리 3과 정리 2](https://arxiv.org/abs/2101.09753v1)의 $[n]$ 인수 | 기약분자를 기준으로 $n=12,27$에서 두 상한 모두 원시 3차 단위근 때문에 이 인수가 깨진다. |
| [B · Guo–Schlosser 네제곱](problems/guo-schlosser-fourth-power/) | [세제곱 정리](https://doi.org/10.1017/S0004972721000630)와 아래 소수 특수화 | 두 상한의 $\Phi_n^4$ 가분성을 증명한다. $d=5$이고 $n$이 소수인 경우 [식 (4.1)](https://arxiv.org/pdf/2012.13672v1#page=8)도 포함된다. |
| [B · Jha 소수 거듭제곱](problems/jha-prime-powers/) | [정리 4.1·6.2·6.1](https://doi.org/10.5281/zenodo.24769400)은 $r=1$이다. [후속 정리 B](https://doi.org/10.5281/zenodo.24817103)에서 VII의 $p^{2r+3}$ 결과를 얻는다. | $p>5$에서 $p^{2r+4}$까지 베르누이 보정항을 구한다. §10(4)는 VII를 묻고 VIII·IX는 동반 결과다. |
| [B · Jha 가중치 3](problems/jha-weight-three/) | [Singer–Zhao 공개본 16쪽](https://arxiv.org/pdf/1512.03691v1#page=16)은 수치 관찰이다. | 두 잉여류를 1로 정한 정리 5.1과 원시 4차 단위근에서의 동치인 명제 5.3을 구분한다. |
| [B · Jha 가중치 4](problems/jha-weight-four/) | [Jha §8.3·§10(3)](https://doi.org/10.5281/zenodo.24769400)은 부족한 랭크를 보고한다. | 명시한 행렬에서 이중합은 $46\to47$, 삼중합은 $189\to191$이다. 원문에 실리지 않은 개별 행과의 동일성은 확인할 수 없다. |
| [C · Dousse–Kim 4.4](problems/dousse-kim-4-4/) | [Munagi–Ngubane 추측 1.3 및 §4](https://doi.org/10.33039/ami.2023.10.001)는 같은 문제를 다시 제시한다. | 모든 양의 정수 $n$에 대해 부분 크기가 $n$부터 $2n-1$까지인 오버파티션의 개수가 양의 차수에서 감소하지 않음을 증명한다. |
| [D · Dousse–Kim 7.2](problems/dousse-kim-7-2/) | [원문 비고 2](https://arxiv.org/pdf/1701.07915v2#page=18)는 성분마다 정점이 달라지는 문제를 설명한다. | $t=1$로 두고 합한 다항식의 단봉성이다. [Keith의 다색 문제에 대한 반례](https://doi.org/10.5281/zenodo.23718211)는 색의 개수와 고정한 변수가 다르다. |
| [E · 래더 박스](problems/ladder-box/) | [2022년 식 (23)·(25)](https://arxiv.org/pdf/2202.12296v2#page=7)에서 (A.3)이 따라온다. [원논문 부록 A](https://arxiv.org/pdf/2611.39615v1#page=7)는 8루프까지 계산했다. | 질량 없는 온셸 조건에서 (A.3)–(A.6) 네 계수를 모든 양의 정수 루프 수에 대해 함께 유도한다. |
| [F · Rogers–Ramanujan](problems/hook-bias/#rogers-ramanujan) | [정리 1.2–1.4](https://arxiv.org/abs/2603.01112v1)의 길이 1·2와 극한 | 고정한 $t\ge3$과 충분히 큰 $n$에서 $r_{1,t}(n)<r_{2,t}(n)$. Lean은 길이 1의 극한을 가정한다. |
| [F · Little Göllnitz](problems/hook-bias/#little-göllnitz) | [정리 1.5–1.7과 §7](https://arxiv.org/pdf/2603.01112v1#page=26)의 길이 1·2와 극한 | 같은 양화 조건에서 $g_{1,t}(n)<g_{2,t}(n)$. Lean은 이 분할족의 길이 1 극한을 가정한다. |
| [G · He–Li–Yang A₃](problems/a3-symbols/) | [제한 없는 차원](https://arxiv.org/pdf/1512.07910v2#page=7)과 [첫 글자 및 인접 조건](https://arxiv.org/pdf/2103.02796v3#page=17)은 다르다. | 첫 글자만 $u,v,w$로 제한해 모든 무게에서 차원을 구한다. 무게 2의 차원은 무제한 55, 첫 글자 제한 11, 인접 조건까지 적용하면 8이다. |
| [H · Lang VI](problems/lang-conjecture-vi/) | [Lang §5](https://arxiv.org/pdf/1907.04410v4#page=8)의 계산은 $\gamma^{-20}$까지다. | $n=12$의 일차항과 상수항은 각각 $\gamma^{-35},\gamma^{-36}$부터 기여한다. 두 계수의 부호로 반증한 부분은 교대부호 조건이다. Lean은 유리수 계산을 검증했다. |
| [I · Kalita–Saikia 6.1](problems/kalita-saikia-6-1/) | [Sarmah–Kalita §6](https://arxiv.org/abs/2612.14686v1)은 $k=1$의 전개를, [Kalita–Saikia 정리 1.4–1.6](https://arxiv.org/abs/2612.30858v1)은 특정 수열에서의 가분성을 다룬다. | [추측 6.1의 두 주장](https://arxiv.org/pdf/2612.30858v1#page=12)을 증명한다. $N\equiv3,5\pmod8$에서 모든 $k$에 대해 $M_k(4N)-M_k(N)$을 법 32로 구한다. $N\equiv5\pmod8$에서는 법 128의 합동식을 $4\mid k$까지 확장한다. |
| [J · Maity–Saikia–Talukdar 8.7](problems/maity-saikia-talukdar-8-7/) | [원문 정리 1.1](https://arxiv.org/pdf/2612.30124v1#page=3)의 $\alpha=0$인 경우는 $128\mid t(72n+69)$를 준다. | [추측 8.7](https://arxiv.org/pdf/2612.30124v1#page=22)의 세 수열에서 $512$의 배수임을 보인다. Lean은 제한 오버파티션의 정의부터 원소 수에 대한 결론까지 검증한다. |
| [K · Andrews–Chan–Kim–Osburn (4.5)](problems/acko-4-5/README.ko.md) | [Kim–Kim–Seo 정리 1.1](https://arxiv.org/pdf/1309.3669v4#page=3)은 $k\ge1$을 고정하고 충분히 큰 $n$에서 $A_k(n)>B_k(n)$을 보인다. | [원문의 두 생성함수](https://arxiv.org/pdf/1309.0381v2#page=11)를 기준으로 모든 $k\ge1$, $n\ge0$에서 [부등식 (4.5)](https://arxiv.org/pdf/1309.0381v2#page=13)를 증명한다. 등호가 성립할 필요충분조건은 $n<2k-1$이고, 이때 두 계수는 모두 0이다. 금지한 크기가 겹치면 한 번만 제외하는 별도 해석은 정리의 범위 밖이다. |

원고 I의 이차형식 표현 수를 비교할 때 [Zagier](https://doi.org/10.1080/00029890.1990.11995566)와 [Jackson](https://doi.org/10.1080/00029890.2000.12005219)의 대합을 사용했다. [Dubach–Mühlböck §2.3](https://arxiv.org/pdf/2103.11389v2#page=9)과 [Elsholtz](https://doi.org/10.1007/978-0-387-68361-4_8)도 참고했다. 조사한 공개 자료에서 추측 6.1의 두 합동식에 대한 선행 증명을 찾지 못했다. 일부 검색 요청에는 접속 제한이나 시간 초과가 있었다.

## 독립적으로 확인할 두 비교

**소수 특수화.** $q=1$이고 상한이 $p-1$인 경우 $d=5$의 허용되는 모든 $r$에 대해 [Guo–Liu–Schlosser 정리 1](https://arxiv.org/pdf/2012.13672v1#page=2)이 $p^4$ 합동식을 증명했다. [Wang 정리 1.2](https://arxiv.org/pdf/2306.02635v1#page=3)는 홀수 소수에서 $p^5$ 정밀도의 보정항을 구했다. $d=7,r=1$에는 [Jha 정리 1.1](https://doi.org/10.5281/zenodo.22761347)이 있다. [원고 B §3](finite-congruences/paper/main.pdf#page=6)에서 짧은 상한으로 옮기는 이유도 설명한다.

**가중치 3.** $p>7$, $p\equiv3\pmod4$에서 $i^2=-1$이라 하자. Singer–Zhao의 식을 이 성분에서 평가한 차이를 $S$, 정리 5.1의 차이를 $\Delta$라 하면 $S=576(1-i)\Delta$이다. 두 차이 모두 좌변에서 우변을 뺀 값이다. $X=\pm1$인 다른 두 성분은 이 비교의 범위 밖이다. [원고 B §5.3](finite-congruences/paper/main.pdf#page=14)의 [Lean 증명](finite-congruences/lean/Four/SZMain.lean)은 유한합에서 두 식의 동치를 보이고 [유한체에서의 원시근 존재](finite-congruences/lean/Four/SZField.lean)도 검증한다. 아래 두 명령은 정수 증명서와 생성한 Lean 소스를 확인한다.

~~~sh
python3 -B finite-congruences/check/singer_jha.py
python3 -B finite-congruences/check/export_singer.py --check
~~~

## English

[Problem index](README.md) · [Manuscripts and packages](downloads/README.md) · [Verification scope](problems/README.md)

This comparison covers eleven manuscripts and eighteen results. The literature checks for A–H were made on 22 December 2026 and those for I and K on 23 December 2026. The comparison for J is with the source paper. Neither the search nor a kernel replay establishes priority.

| Entry | Earlier result and scope of this manuscript |
| --- | --- |
| [A · Jha (9)](problems/jha-equation-9/) | The second proof derives the sum from [Shalev, Theorem 3.1(ii)](https://arxiv.org/pdf/2610.04770v1#page=5) by coefficient extraction and a telescoping correction. Lean checks the independent WZ proof. |
| [A · Jha 9.5](problems/jha-9-5/) | [Jha, Theorem 9.1(2)–(3)](https://doi.org/10.5281/zenodo.24769400) gives the $p^8$ result for Zhao's series and reduces the next digit to a finite sum. Lean verifies the vanishing of that sum. The $p^9$ corollary also uses Jha's reduction. |
| [B · Ni 3.1](problems/ni-3-1/) | [Liu](https://doi.org/10.4064/cm7462-11-2018) treats the classical prime specialization. [Ni](https://arxiv.org/abs/2607.04583v2) gives one cyclotomic factor and asks for the square at $n\equiv3\pmod4$. Theorem 2.1 treats both odd classes. |
| [B · Guo–Schlosser 3](problems/guo-schlosser-3/) | For reduced numerators the examples at $n=12,27$ obstruct the factor $[n]$ at a cube root in [Conjecture 3, Lemma 3 and Theorem 2](https://arxiv.org/abs/2101.09753v1). |
| [B · Fourth power](problems/guo-schlosser-fourth-power/) | Theorem 3.1 raises the [third power](https://doi.org/10.1017/S0004972721000630) to the fourth at primitive roots, including [Guo–Liu–Schlosser (4.1)](https://arxiv.org/pdf/2012.13672v1#page=8). The ordinary $d=5$ congruence and its refinement for odd primes appear in [Theorem 1](https://arxiv.org/pdf/2012.13672v1#page=2) and [Wang, Theorem 1.2](https://arxiv.org/pdf/2306.02635v1#page=3). [Jha](https://doi.org/10.5281/zenodo.22761347) treats $d=7,r=1$. |
| [B · Prime powers](problems/jha-prime-powers/) | [Jha](https://doi.org/10.5281/zenodo.24769400) proves the three prime cases and asks about VII. His [follow-up, Theorem B](https://doi.org/10.5281/zenodo.24817103), gives precision $p^{2r+3}$ for VII upon specialization. Theorem 4.1 determines the next digit for VII, VIII and IX. |
| [B · Weight three](problems/jha-weight-three/) | [Singer and Zhao, p. 16](https://arxiv.org/pdf/1512.03691v1#page=16), report numerical evidence. [Proposition 5.3](finite-congruences/paper/main.pdf#page=14) proves equivalence at a primitive fourth root for the primes in Theorem 5.1. [Lean](finite-congruences/lean/Four/SZMain.lean) checks the equivalence and the colored identity. The [integer check](finite-congruences/check/singer_jha.py) also verifies the minor. |
| [B · Weight four](problems/jha-weight-four/) | [Jha, §8.3](https://doi.org/10.5281/zenodo.24769400), gives rank gaps. The explicit rows produce the indicated gains in the specified projection. Individual unpublished rows cannot be compared. |
| [C · Dousse–Kim 4.4](problems/dousse-kim-4-4/) | [Munagi and Ngubane, Conjecture 1.3](https://doi.org/10.33039/ami.2023.10.001), revisit the overpartition question. The paper proves monotonicity in positive degree for both parities. |
| [D · Dousse–Kim 7.2](problems/dousse-kim-7-2/) | All overline counts are summed at $t=1$. [Remark 2](https://arxiv.org/pdf/1701.07915v2#page=18) explains the distinct peaks. The [three-color counterexample](https://doi.org/10.5281/zenodo.23718211) concerns a different array. |
| [E · Ladder box](problems/ladder-box/) | The leading coefficient follows from [Arkani-Hamed, Hillman and Mizera, (23)–(25)](https://arxiv.org/pdf/2202.12296v2#page=7). [Cesinger et al.](https://arxiv.org/pdf/2611.39615v1#page=7) checked eight loops. The integral argument gives all four coefficients at every positive loop order. |
| [F · Rogers–Ramanujan](problems/hook-bias/#rogers-ramanujan) | [Dhar et al., Theorems 1.2–1.4](https://arxiv.org/abs/2603.01112v1) cover the small lengths and limits. For every fixed $t\ge3$ the inequality holds eventually. Lean assumes the corresponding one-hook limit. |
| [F · Little Göllnitz](problems/hook-bias/#little-göllnitz) | [Theorems 1.5–1.7 and §7](https://arxiv.org/pdf/2603.01112v1#page=26) concern the second partition pair. The threshold may depend on $t$. The second one-hook limit is a Lean hypothesis. |
| [G · A₃](problems/a3-symbols/) | The dimension at weight two is [55 without restrictions](https://arxiv.org/pdf/1512.07910v2#page=7), 11 with physical first entries, and [8 with additional adjacency conditions](https://arxiv.org/pdf/2103.02796v3#page=17). The manuscript counts the middle space in every weight. |
| [H · Lang VI](problems/lang-conjecture-vi/) | [Lang, §5](https://arxiv.org/pdf/1907.04410v4#page=8), expands through $\gamma^{-20}$. The two coefficients of $P_{12}$ that disprove sign alternation first enter at orders 35 and 36. Lean covers the finite calculation. |
| [I · Kalita–Saikia 6.1](problems/kalita-saikia-6-1/) | [Sarmah and Kalita, §6](https://arxiv.org/abs/2612.14686v1) give the expansion for one overpartition. [Kalita and Saikia, Theorems 1.4–1.6](https://arxiv.org/abs/2612.30858v1) give divisibility along progressions. Manuscript I proves [both parts of Conjecture 6.1](https://arxiv.org/pdf/2612.30858v1#page=12), computes the difference modulo 32 for all $k$ when $N\equiv3,5\pmod8$ and extends the congruence modulo 128 to $4\mid k$ for $N\equiv5\pmod8$. |
| [J · Maity–Saikia–Talukdar 8.7](problems/maity-saikia-talukdar-8-7/) | At $\alpha=0$, [Theorem 1.1](https://arxiv.org/pdf/2612.30124v1#page=3) gives $128\mid t(72n+69)$. Manuscript J proves divisibility by $512$ on all three progressions in [Conjecture 8.7](https://arxiv.org/pdf/2612.30124v1#page=22). The Lean theorem starts with the set of restricted overpartitions. |
| [K · Andrews–Chan–Kim–Osburn (4.5)](problems/acko-4-5/) | [Theorem 1.1 of Kim, Kim and Seo](https://arxiv.org/pdf/1309.3669v4#page=3) gives strict inequality for each fixed $k\ge1$ and sufficiently large $n$. Manuscript K starts from the [two generating series](https://arxiv.org/pdf/1309.0381v2#page=11) and proves [inequality (4.5)](https://arxiv.org/pdf/1309.0381v2#page=13) for every $k\ge1$ and $n\ge0$. Equality holds exactly when $n<2k-1$, where both coefficients vanish. The separate interpretation that forbids a coincident part size only once lies outside this theorem. |

Manuscript I uses the involutions of [Zagier](https://doi.org/10.1080/00029890.1990.11995566) and [Jackson](https://doi.org/10.1080/00029890.2000.12005219). See also [Dubach and Mühlböck, §2.3](https://arxiv.org/pdf/2103.11389v2#page=9), and [Elsholtz](https://doi.org/10.1007/978-0-387-68361-4_8) for related fixed-point arguments. Searches for the arXiv identifier, the authors and “missing integers” in overpartitions on arXiv, OpenAlex, Crossref, DataCite, Zenodo and GitHub located no earlier proof of the two congruences in Conjecture 6.1. Some arXiv API queries hit rate limits and some requests timed out.

The comparison draws on the original statements, related papers and public records indexed by arXiv, Zenodo, Crossref, DataCite, OpenAlex, INSPIRE, Semantic Scholar and GitHub. Some full texts were inaccessible. For Singer and Zhao the page and the numerical status refer to arXiv v1. For Liu's formula the cross-reference is Ni's equation (1.8).
