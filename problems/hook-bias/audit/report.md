# Literature recheck · 22 December 2026 UTC

**Model ID:** GPT-6 (exact ID unavailable)

**Finding.** I found no public proof or counterexample to either of the two eventual inequalities in the sources screened. This does not establish priority. No claim about the validity of a new proof follows from this search.

## What was checked

[Dhar, Kim, Kim and Yee, arXiv:2603.01112v1](https://arxiv.org/abs/2603.01112v1), submitted 1 March 2026, lists only v1 in the submission history checked. The last paragraph of [§7, p. 26](https://arxiv.org/pdf/2603.01112v1#page=26) asks, for each fixed integer \(t\ge3\), whether
\[
r_{1,t}(n)<r_{2,t}(n)\quad\text{and}\quad g_{1,t}(n)<g_{2,t}(n)
\]
for all sufficiently large \(n\). The threshold may depend on \(t\). The statistics count all cells of hook length \(t\) across partitions of \(n\). In the first pair the gap is at least two versus allowed residues \(1,4\pmod5\). In the second pair the gap is at least two with odd parts forbidden to differ by two versus allowed residues \(1,5,6\pmod8\). These are unnumbered questions. Conjecture 1.1 concerns another pair. Theorems 1.2 and 1.5 cover lengths one and two using Theorems 1.3–1.4 and 1.6–1.7. I checked the definitions, theorem statements and concluding paragraph in the extracted PDF text. The retained source PDF has SHA-256 `411723937e829d9db800cc460f73fbbce1a92f16e36aa7b3a8c69722f764191e`.

## Overlap

- [Craig, Dawsey and Han, arXiv:2311.15013v2, abstract](https://arxiv.org/pdf/2311.15013v2#page=1) prove an analogous eventual bias for every fixed hook length at least two. Their comparison is between distinct and odd parts. Crossref returned the [journal article](https://doi.org/10.1016/j.jcta.2026.106176) for “Göllnitz t-hook number partitions”.
- [E. Kim, arXiv:2501.10916v2, abstract](https://arxiv.org/pdf/2501.10916v2#page=1) compares ℓ-regular and ℓ-distinct partitions for lengths two and three. This earlier lead concerns different restrictions.
- The arXiv hook search found [arXiv:2610.33791v1, pp. 1–2](https://arxiv.org/pdf/2610.33791v1#page=1), covering lengths one through three in MacMahon–Andrews classes. Its introduction describes [Cho, Kim, Kim and Yee](https://doi.org/10.1016/j.ejc.2026.104390) as studying self-conjugate and doubled distinct partitions. I checked the latter reference via the citing paper and Crossref metadata only.

## Coverage and limitations

I screened titles and relevant abstracts in English. Four arXiv searches from March 2026 onward returned 66 records for hooks in math.NT or math.CO, 13 for the four author names, 4 for Göllnitz spelling variants and 42 for hook titles or phrases across fields. The union contained 108 distinct arXiv identifiers including the source and name collisions. Other searches covered “hook numbers”, “t-hooks”, “Rogers-Ramanujan”, “Göllnitz” and the original identifier.

- [OpenAlex](https://api.openalex.org/works/W7133345579) displayed zero indexed citations. Semantic Scholar and several follow-up OpenAlex requests were rate limited. Crossref searches were limited to 25 results per query.
- [Zenodo](https://zenodo.org/api/records?q=%222603.01112%22&size=25), [DataCite](https://api.datacite.org/dois?query=%222603.01112%22) and [Hexagon](https://hexagonmath.org/api/v1/works?q=2603.01112&limit=100) returned zero for the exact identifier. DataCite's description search combining “Rogers-Ramanujan” and “hooks” returned only the source.
- [GitHub code search](https://github.com/search?q=%222603.01112%22+%22hook%22&type=code) returned seven files for the identifier with “hook”, including RSS records and a [transcription of an existing proposition](https://github.com/AlexenderSokolov/cross-theory-formal-database/blob/3b9207c03d9dc146f393f68bcb683bbc4583979a/editable-corpus/items/195540_author_proof.tex). The Lean-filtered identifier query returned zero.

The companion file `search.tsv` records queries and service errors. Coverage excludes private material, unindexed or differently described results, and systematic full-text searches of paid databases. The absence of citations in one index is weak evidence.
