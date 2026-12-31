# Mirror symmetry research and Lean verification

**Model ID:** GPT-6 (exact ID unavailable)

[한국어 안내](README.ko.md) · [Mirror maps, PDF](paper/mirror-maps.pdf) · [Equal periods, PDF](paper/equal-periods.pdf) · [Hausdorff moments, PDF](paper/hausdorff.pdf) · [Calabi–Yau index, PDF](paper/index.pdf) · [Sunset integrals, PDF](paper/sunset-radius.pdf) · [Triangles, PDF](paper/triangles.pdf) · [Survey in Korean](survey/README.ko.md) · [Lean sources](lean/MirrorPeriods) · [Kernel report](lean/audit/status.txt)

These research drafts give coefficient proofs and counterexamples. OpenAI Codex wrote and checked the accompanying Lean 4 project. The comparison with the source papers is a mathematical reading of their definitions. Independent review and priority assessment remain open.

## Results

The statement labels below refer to the linked versions. Lean names are relative to `MirrorPeriods`.

| Question | Answer in this project | Formal entry point |
|---|---|---|
| [Bleau–Sheridan A(1) and B](https://arxiv.org/pdf/2409.07601v3#page=4) | Every individual naive and true component is integral under their Fano hypothesis. The true component includes the allowed negative exponents. | [`Rows.conjecture_A1` and `Rows.conjecture_B`](lean/MirrorPeriods/Integrality.lean) |
| [Bleau–Sheridan A(2)](https://arxiv.org/pdf/2409.07601v3#page=4) | False. A four-dimensional Fano sum has seven distinct input vectors. Both the logarithm of one naive unit and the unit itself have coefficient $-4$. | [`BS.negative` and `BS.not_conjecture_A2`](lean/MirrorPeriods/Counterexample.lean) |
| When is the sign assertion valid? | It holds for a reflexive sum, including the nef-partition setting, and for a single row. | [`Rows.positivity_reflexive`](lean/MirrorPeriods/Reflexive.lean) and [the row criterion](lean/MirrorPeriods/Omission.lean) |
| [Adolphson–Sperber 6.3](https://arxiv.org/pdf/1402.5173v1#page=16) | All individual Cayley coordinates have integral coefficients. This includes base coordinates and the prefactor in the original variables. | [`AS.conjecture_6_3`](lean/MirrorPeriods/AdolphsonSperber.lean) |
| [Belmans–Galkin–Mukhopadhyay 6.10](https://arxiv.org/pdf/2610.08348v1#page=18) | No. For each $n$ there are $2^n$ distinct shapes of symmetric walks in dimension three, all uniform with twelve vertices and the same full sequence of return probabilities. | [`Walk.large_family` and `Walk.not_question_6_10`](lean/MirrorPeriods/Walk/Family.lean) |
| [Krattenthaler–Rivoal, arXiv Conjecture 1.9](https://arxiv.org/pdf/1102.5375v1#page=7) | The direct series has the full predicted sign pattern, including all earlier degrees. | [`Moments.kr_signs`](lean/MirrorPeriods/Moments/Signs.lean) |
| [Esser–Totaro 7.4](https://arxiv.org/abs/2308.08034v4) | The arithmetic defect is nontrivial in dimensions 159, 254, 764 and 892. After reduction the logarithmic growth exponent relative to the Sylvester sequence is 2. | [`Index.four_losses` and `Index.quotient_order`](lean/MirrorPeriods/Index/Charges.lean), [growth](lean/MirrorPeriods/Index/Growth.lean), [limit](lean/MirrorPeriods/Index/IndexLimit.lean) |
| [Maennel–Vanhove (11.5)](https://arxiv.org/pdf/2610.10828v2#page=44) | For every $n\ge4$ the logarithmic potential has a unique maximum at $u=n^2$. The inverse Taylor radius also follows directly in Lean. | [`Sunset.condition_11_5`](lean/MirrorPeriods/Sunset/Potential.lean) and [`Sunset.mirrorInverse_radius`](lean/MirrorPeriods/SunsetExtra/Radius.lean) |
| [Gräfnitz 1.46](https://arxiv.org/pdf/2503.18661v1#page=22) | Both periodicity predictions hold with explicit thresholds. | [Fixed side](lean/MirrorPeriods/Triangles/Insertion.lean), [fixed difference](lean/MirrorPeriods/Triangles/Diagonal.lean), [sharpness](lean/MirrorPeriods/Triangles/Sharp.lean) |
| [Gräfnitz 1.32](https://arxiv.org/pdf/2503.18661v1#page=16) | An admissible pair at sides $4,4t+5$ has impossible layer conditions for each $t≥1$. | [`Triangles.nonrealizable`](lean/MirrorPeriods/Triangles/Obstruction.lean) |

The [prior repository note](../k3-midpoint/mirror-symmetry-problems.ko.md) already gives a pair with six versus twelve vertices. The strengthening here fixes the vertex count and makes the family arbitrarily large. The common period sequence can depend on $n$.

Several answers have precedents. See [Tang](https://aixiv.online/abs/2611.00016) and [Chen](https://doi.org/10.5281/zenodo.25549796) for the two mirror maps, [DannyExperiments](https://doi.org/10.5281/zenodo.24666177) for the binary walk family, and [Pineda Montoya, Theorem A](https://aixiv.online/abs/2612.12004) for the moment problem. The 159-dimensional obstruction is due to Jihao Liu as noted in the [authors’ update](https://arxiv.org/abs/2308.08034v4). These files give our own proofs and formal checks.

## Proofs and scope

The [kernel coverage record](notes/kernel-coverage.ko.md) maps each draft to the current Lean entry points and identifies remaining gaps. The verification sections in the PDFs describe the original snapshots.

- [Zero-mutable triangles](paper/triangles.tex) · [Korean source comparison](notes/triangles-audit.ko.md). Lean proves the numerical periods, the polynomial obstruction and the [two-sided growth estimate](lean/MirrorPeriods/TrianglesExtra/Colors.lean). The paper gives the geometric transport argument and the classification for residues $1$ and $-1$.

- [Sunset integrals](paper/sunset-radius.tex) · [Korean source comparison](notes/sunset-audit.ko.md). Product Haar integration, logarithmic integrability, the potential bound the cut infimum, the [analytic inverse radius](lean/MirrorPeriods/SunsetExtra/Radius.lean), and its all-orders expansion in the dimension are formalized. The analytic proof of the exact radii and eventual alternation for all diagonal descendants uses a separate [finite interval certificate](checks/sunset/README.md).
- [Index loss](paper/index.tex) · [Korean source comparison](notes/index-audit.ko.md). The charge equations give the exact reduced order. The uniform lower bound and the limiting logarithmic exponent are formalized. The extension covers quantitative polynomial estimates and the [volume character on the tangent quotient](lean/MirrorPeriods/IndexExtra/Volume.lean).
- [Hausdorff moments](paper/hausdorff.tex) · [Korean source comparison](notes/hausdorff-audit.ko.md). The finite grid proof and the limit for arithmetic tuples are formalized. The real parameter [sharp criterion](lean/MirrorPeriods/MomentsExtra/NegativeAxis.lean) and the [univalence proof](lean/MirrorPeriods/MomentsExtra/Sector.lean) are included.

- [Mirror maps](paper/mirror-maps.tex) · [Korean source comparison](notes/map-audit.ko.md). A support bound separates lattice weights in a Frobenius expansion. The resulting congruences imply integrality of an exponential of normalized constant terms. Both charts reduce to this construction. For the Cayley coordinates the paper derives the explicit harmonic factors from Theorem 4.11 of Adolphson–Sperber. The formalization now [derives those coefficients](lean/MirrorPeriods/Absolute/Compatibility.lean) from the support and product rules.
- [Equal periods](paper/equal-periods.tex) · [Korean source comparison](notes/walk-audit.ko.md). Reflecting subsets of triangular factors preserves the constant terms of every power. The maximum ratio of parallel differences of vertices recovers the subset. The formal statement uses real coefficients, actual real convex hulls, and arbitrary real linear equivalences. It now [proves the return formula](lean/MirrorPeriods/Walk/Paths.lean) by counting paths.
- The geometric interpretation of the naive map at the end of §1.3 of Bleau–Sheridan and the separate planar question in the prior repository note require additional arguments.

## Reproduce

From this directory, with Bash, Python 3.9+ and elan installed, run

```sh
cd lean
bash verify.sh
bash crosscheck.sh
```

The [toolchain](lean/lean-toolchain) is Lean 4.35.0. [Lake](lean/lake-manifest.json) pins mathlib and its dependencies. The first full build needs network access to obtain the toolchain, packages and cache. The scripts write reports in `lean/audit/` and a compressed proof closure in this directory.

The [declaration list](lean/audit/theorems.txt) includes generated theorems. The [auditor](lean/scripts/kernel_audit.py) loads every project module, collects axioms for all declarations, prints axioms for every public theorem, checks the [full logical inventory](lean/audit/coverage.tsv) against the exported proof closure and replays it in Lean's empty kernel. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. [Two additional checkers](lean/crosscheck.sh) process the same export. These checks certify the Lean propositions. They cannot check the attribution, source translation or the novelty of the mathematical statements.

To build the papers, run `latexmk -pdf -no-shell-escape *.tex` in [paper/](paper/).
