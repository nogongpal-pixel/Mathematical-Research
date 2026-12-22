# A finite certificate for the sign failure

Run the following in this directory with elan installed. The toolchain is Lean 4.24.0. The dependency revisions are pinned in `lake-manifest.json`.

```sh
lake exe cache get
bash verify.sh
```

## What the checks mean

In Section 4 of [the paper](../lang-vi.pdf), specialize the polynomials to the dual numbers at v = 1. Each entry consists of a value and its first derivative. The triangular recurrences determine them row by row. Rational tables are included so that the Lean kernel can check each equality by direct reduction.

| File | Scope |
|---|---|
| [Value.lean](Lang12/Value.lean) | Each of the 91 even moments, 91 odd moments and 13 inverse-power coefficients at v = 1, their final sum and its sign |
| [Slope.lean](Lang12/Slope.lean) | All 195 derivative entries by the product rule, the linear coefficient of the polynomial, its sign and simultaneous negativity |
| [Lang12.lean](Lang12.lean) | Failure of the necessary opposite-sign condition |
| [Statements.lean](Statements.lean) | Recurrence definitions, theorem types and axiom dependencies |
| [Replay.lean](Replay.lean) | Kernel replay of project declarations over imported dependencies |

The checks include row zero and every pair of indices with n + j ≤ 12. The right-hand sides use only earlier rows for the moment arrays. The inverse-power recurrence additionally uses the current value of B. Every index is in the indicated ranges. The exact constants are theorems `Lang12.value_checked` and `Lang12.slope_checked`. The definitions use rational inputs and the kernel's own reduction via `decide +kernel`.

See [the full log](verify.txt) and [the replay excerpt](replay.txt). The project builds with `--trust=0` and warnings as errors. The replay rejects local axioms, unsafe and partial declarations and any transitive axiom outside the three standard axioms reported in the log. This verifies finite arithmetic. The reduction of the integral equations to the certificate, analytic convergence, uniqueness and the general leading term are proved in the manuscript.
