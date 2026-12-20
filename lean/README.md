# Jha's equation (9) in Lean 4

The entry point is `Jha.equation_nine` in [Jha.lean](Jha.lean). It asserts a real
`HasSum` with the index shifted by one, so the first term is at t = 1. This is
equation (9), p. 28 and problem (2), p. 30 in
[Sumit Kumar Jha's preprint](https://doi.org/10.5281/zenodo.24769400).
The formalization covers the direct rational WZ proof only. It makes no use of
the parametric identity in Shalev and makes no assertion about congruence (C).

## Reproduce

Install Lean using elan. The repository pins Lean 4.24.0 and Mathlib v4.24.0
(commit f897ebcf72cd16f89ab4577d0c826cd14afaafc7). From this directory run

```sh
lake exe cache get
bash check.sh
```

Lake downloads the pinned external dependencies on the first run. Keep the
manifest intact. The cache step requires a network connection. The checker
works from built modules and does not fetch source files. If memory is
limited set LEAN_NUM_THREADS=1 before building.

## Verification boundary

1. Lake elaborates and kernel-checks the proof.
2. [Audit.lean](Audit.lean) restates the target without local definitions,
   replacing the natural-number cast of n + 1 by the real sum of n and 1.
   It reports the axioms of the main result and key intermediate theorems.
3. [Replay.lean](Replay.lean) reads the main proof term and gathers its
   transitive dependencies, including the needed Mathlib and core declarations.
   It rejects unsafe and partial dependencies and any axiom outside
   `propext`, `Classical.choice`, and `Quot.sound`. It starts an empty Lean
   environment at trust level zero, replays equality and installs the primitive
   quotient declaration once. It replays the remaining dependencies in module
   order, retaining the kernel environment between modules. Finally it checks
   the type and universe parameters of every gathered declaration, and the
   type and value of the main theorem against the input.
   This uses Lean's own kernel. Its scope is the proof's dependency closure.

## Source map

| Module | Content |
| --- | --- |
| Jha.Defs | Coefficients, rational functions and the summand |
| Jha.Regular | Differentiability on the right half-plane |
| Jha.WZ | Polynomial certificate and rational WZ identity |
| Jha.Factorial, Jha.Term | Boundary derivative, including the first index |
| Jha.Bound | Uniform geometric estimate for the recurrence |
| Jha.GTop | Vanishing of the derivative at the upper boundary |
| Jha.Combine | Differentiated pair, Euler sum, derivative estimate and normalization |
| Jha.Sum | Absolutely summable double array and telescoping |
| Jha | Unconditional real series identity |
