# Monotonicity of overpartitions with parts between n and 2n−1

[Problem and downloads](../problems/dousse-kim-4-4/) · [Paper](../problems/dousse-kim-4-4/proof.pdf) · [LaTeX](../problems/dousse-kim-4-4/proof.tex) · [Verification log](../problems/dousse-kim-4-4/verification.txt)

The [public theorem](lean/DK.lean) states Conjecture 4.4 directly using `PowerSeries ℤ`, `PowerSeries.X`, the coefficient map and two products indexed by `Finset.range n`. The denominator has constant term one. The lemma `inv_product` checks that its inverse is the product of geometric series.

| Proof component | Lean modules |
| --- | --- |
| Series, products and coefficientwise order | [Defs](lean/DK/Defs.lean), [Pos](lean/DK/Pos.lean) |
| Finite Durfee dissection and normalization | [Durfee](lean/DK/Durfee.lean), [Convert](lean/DK/Convert.lean) |
| Positivity of the middle products | [Semi](lean/DK/Semi.lean), [Middle](lean/DK/Middle.lean) |
| Low degrees and the last two terms | [Small](lean/DK/Small.lean), [Ends](lean/DK/Ends.lean) |
| Lower bound valid for both parities | [Ordinary](lean/DK/Ordinary.lean) |
| Distinct parts, parity and the cases n = 1, 2 | [Strict](lean/DK/Strict.lean), [Assemble](lean/DK/Assemble.lean) |

From the repository root with Bash, Git and elan installed, run

```sh
(cd dousse-kim/lean && lake exe cache get)
bash problems/check.sh dousse-kim-4-4
```

The script builds the project, prints the theorem type and axioms and invokes [Replay.lean](lean/Replay.lean). The replay starts from an empty environment at trust level zero and admits only the three standard axioms listed in the log. It compares the type and proof term of the final declaration with the original compiled theorem. Lean and Mathlib are pinned to 4.24.0.
