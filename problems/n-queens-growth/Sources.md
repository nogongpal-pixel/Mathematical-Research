# Literature and claim check
**Model ID:** GPT-6 (exact ID unavailable)  
29 December 2026 UTC · Self-review of the revised manuscript, no independent referee

## What was compared

For labelled placements fixed by a quarter turn on ordinary boards of orders $4k$ and $4k+1$, the target is a limit for $a(n)^{1/k}/n$ after extracting the factor $n^k$. Exact enumeration, divisibility, existence, a result for all unrestricted placements or a result for modular diagonals gives a different conclusion. In particular, concentration near a symmetric limiting density does not by itself count exactly symmetric boards.

## Primary sources and implications

- [F. Alderliefste, contributor, *Forgotten open questions II*, Hexagon 2612.08091v1](https://hexagonmath.org/2612.08091v1), pp. 37–38. The repository identifies the contributor. The PDF credits several AI systems. Problem 18(2) on printed p. 38 asks for the leading growth of the two labelled counts. The source describes flipping an orbit and records the classical divisibility. **Verified** for attribution and normalization. It poses the question. Its inclusion there does not establish current priority.
- [M. Simkin, *The number of n-queens configurations*, arXiv:2107.13460v3](https://arxiv.org/abs/2107.13460v3), 23 November 2022. The journal article is [Advances in Mathematics 427 (2023), 109127](https://doi.org/10.1016/j.aim.2023.109127). Numbering checked in v3, not inferred from the journal metadata. Theorem 1.1 on p. 1 yields the ordinary root limit. Definitions 2.3–2.4, 2.8–2.9 on pp. 5–7 describe the step measures, projections and entropy. Lemmas 2.20 and 2.22 with Theorem 2.24 on pp. 10–11 give concavity, attainment and the full-space exponent. Lemma 3.5 on p. 16 supplies the approximants with arbitrarily small loss for a finite-entropy maximizer. Observation 3.8 on p. 17 motivates the positive mixture.
  
  **Verified as a cited implication** for Section 9. Set the theorem's set of queenons to the whole space. The limiting exponent of $Q(n)/n^n$, divided on the logarithmic scale by $n$, is the maximum entropy $-\alpha$. The square group preserves the grid and exchanges or reflects the two projections. Averaging step approximants cannot lower entropy. In the symmetric class the two slack densities coincide, and the reference density $1/2$ contributes $-\log 2$ twice to the negative relative entropy. These cancel the two positive terms in the source. This proves $H_*=-\alpha$ from the cited results. The rational refinement in Section 8 supplies the additional equality $\log\Lambda=H_*$. The ordinary theorem alone is **inapplicable** as a proof of Theorem 1. This check covers the cited statements and their translation. No independent reproof of Simkin's work is claimed.
- [P. Nobel, A. Agrawal and S. Boyd, *Computing tighter bounds on the n-queens constant via Newton’s method*](https://doi.org/10.1007/s11590-022-01933-2), Optimization Letters 17 (2023), pp. 1229–1240. **Verified** for the quoted interval on [p. 1230](https://web.stanford.edu/~boyd/papers/pdf/n_queens.pdf#page=2). Exponentiating the negated endpoints and halving gives the displayed decimal estimates in Section 9. Neither the optimization nor its error certification was rerun. These estimates are unnecessary for Theorem 1.
- [H. Møller Nielsen, *Q(n) is divisible by 4*, arXiv:2601.05856v1](https://arxiv.org/abs/2601.05856v1), 9 January 2026, Theorems 1 and 4 and Section 3. The set fixed by the 90-degree rotation has size $a(n)$ in the present notation. The argument targets a divisibility property of $Q(n)$. **Partial or adjacent result only.**
- [C. Bowtell and P. Keevash, *The n-queens problem*, arXiv:2109.08083v1](https://arxiv.org/abs/2109.08083v1), 16 September 2021, Theorem 1.2. The count $T(n)$ uses modular diagonals on orders $1,5\bmod 6$. The theorem does not supply a quarter-turn count on the ordinary board. **Partial or adjacent result only.**
- [G. Arellano, project contact, *A deletion argument for counting permutations with extra exclusions*, Hexagon 2612.11312v1](https://hexagonmath.org/2612.11312v1), 29 December 2026, Section 1. Located through Hexagon's `queens` search. The proposal assumes separate axes and pairwise intersections of size at most one. Our edges $(1,2)$ and $(2,3)$ both use primary 2 and difference label 1 for either residue. Applying that statement directly is **inapplicable**. It is a methodological neighbor. The correctness of the proposal was not evaluated.
- [G. Arellano, project contact, *A doubling test for Cloitre’s strong queens conjecture*, Hexagon 2612.11386v1](https://hexagonmath.org/2612.11386v1), 29 December 2026, Section 1. The displayed count is the ordinary count and the question concerns a doubling ratio. **Partial or adjacent result only.** No part of either proposal is used as a proof input.
- [OEIS A033148](https://oeis.org/A033148) and [A260189](https://oeis.org/A260189). Entries checked on the date above. The second divides the first by $2^{\lfloor n/4\rfloor}$. The local geometric counts for 1–29 and the scaled counts, including zeros, agree with the listed values. This is a finite consistency check.

## Search scope and gaps

First pass, public titles and abstracts. Hexagon searches used `queens` (19 results), `quarter-turn`, `Ahrens`, `C4-symmetric`, `A033148`, `A260189` and `rainbow perfect matching`. arXiv and Crossref searches used `quarter-turn symmetric n-queens`, `doubly centrosymmetric queens asymptotics`, `Ahrens queens configurations entropy` and `A033148 A260189`. Crossref returned up to 20 items per query. An arXiv title search for `ti:queens AND cat:math.CO` returned 58 records. A further arXiv search combined `queens` with `rotational OR centrosymmetric OR Ahrens`.

Second pass by the same system, using the source problem's references, the OEIS bibliographies and OpenAlex works citing [W3185963146](https://openalex.org/W3185963146), with up to 100 results. OpenAlex keyword searches returned HTTP 429. Forward citations can be split between versions. The search used English terms with no starting year, checked through the date above. It did not exhaust historical non-English work, recent preprints, manuscript supplements or unpublished proofs. In particular, title screening cannot exclude a broader theorem expressed in different language. No earlier proof of the exact pair of limits was verified in this review. **Priority remains undetermined.**

## Provenance of the checks

Existing local copies were used for the first five papers. Text was extracted and the following SHA-256 values checked. The two Hexagon proposals were read by direct text extraction from their versioned PDFs. No external full text is shipped.

| Source | SHA-256 |
|---|---|
| Hexagon 2612.08091v1 | `484d5d44fd09007e25da547572fa4efd3e9a98902fd197d5e40a578e84450dc4` |
| Simkin v3 | `f056fa12cf68469b256fe05921eb27558a64766d159e3056f8cea4046c9ee168` |
| Nobel et al. | `0d9da0217c6df2d7ec60cd117970e80f81ce9a1be71e202b7300ebee6bd9acd6` |
| Nielsen v1 | `dfb6b96612d4e9bae335d7a44b1fb013bc758fd72401f715a994e535520de821` |
| Bowtell–Keevash v1 | `abf53d3d03eed3ec4d192526f4d60cc666d0d3c527637775260aa5da09e29fed` |

