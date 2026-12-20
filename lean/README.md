# Jha’s equation (9) and Conjecture 9.5 in Lean 4

The two entry points use the notation of
[Sumit Kumar Jha’s preprint](https://doi.org/10.5281/zenodo.24769400), §9.5 and §10.

| Result | Lean source | Statement |
| --- | --- | --- |
| Equation (9), §10 problem 2 | [`Jha.equation_nine`](Jha.lean) | A real `HasSum` including convergence and the value −2π⁴/5 |
| Conjecture 9.5, §10 problem 1 | [`Jha.conjecture_9_5`](Jha/Congruence.lean) | For every prime p > 5, the rational sum in (C) has numerator divisible by p and denominator prime to p |

Both statements use t = i + 1. The congruence uses exactly (p − 1)/2 terms.
Its conclusion takes the numerator and denominator **after** forming the
original sum in ℚ. In particular the summand with 3t − 1 = p, when present,
is accounted for. The argument proves the cancellation in ℚ before reduction.

The formalization does not invoke Shalev's theorem. The paper's corollary
on Zhao's truncation modulo p⁹ uses Jha's Theorem 9.1(3) externally.
Neither that reduction nor the separate proof via Shalev is formalized here.

## Reproduce

Install [elan](https://github.com/leanprover/elan). This directory pins Lean
4.24.0 and Mathlib v4.24.0 (commit f897ebcf72cd16f89ab4577d0c826cd14afaafc7).
Keep the manifest intact. From this directory run

```sh
lake exe cache get
bash check.sh
```

The cache step downloads the pinned external dependencies and build cache.
Set `LEAN_NUM_THREADS=1` before building if memory is limited. To repeat just
one kernel replay after a successful build, use one of the last two commands below.

```sh
lake build Jha
lake env lean -s 65536 --run Replay.lean congruence
lake env lean -s 65536 --run Replay.lean real
```

## What the check does

1. Lake builds both proofs. [Audit.lean](Audit.lean) restates both targets
   with standard definitions and prints the axioms of the principal results.
2. For each target separately, [Replay.lean](Replay.lean) collects the proof's
   transitive dependencies, including the necessary Mathlib and core declarations.
   It rejects unsafe or partial dependencies and any axiom outside
   `propext`, `Classical.choice` and `Quot.sound`.
3. Each replay starts from an empty Lean kernel environment at trust level zero.
   It replays equality, installs the primitive quotient declaration once and
   rechecks the remaining declarations in module order. It compares the type
   and universe parameters of every dependency and checks the final theorem's
   type and proof term against the input. The two dependency sets overlap.

The replay uses Lean's own kernel. See [verification.txt](verification.txt)
for the recorded run and input checksums.

## Module map

### Congruence (C)

| Module in Jha/ | Role |
| --- | --- |
| CDefs | Products and the WZ pair over dual numbers of the prime field |
| CStep, CCert, CWZ | Unit denominators, recurrences, polynomial certificate and finite WZ relation |
| CReflect | Reversal of rising factorials and reflection of the certificate |
| CHarm, CEdge | Reciprocal fourth powers and the zero boundary rows |
| CGrid | Finite summation on a rectangle and a triangle |
| CBoundary | Linear coefficient at 1 in factorial form |
| CRat | Exact cancellation, reduction modulo p and rational divisibility |
| Congruence | Theorem with only primality and p > 5 as hypotheses |

### Real identity

| Module in Jha/ | Role |
| --- | --- |
| Defs, Regular | Rational functions, summand and differentiability |
| WZ | Polynomial certificate and rational WZ identity |
| Factorial, Term | Boundary derivative including the first term |
| Bound, GTop | Geometric estimate and vanishing upper boundary |
| Combine, Sum | Euler sum, Cauchy estimate, absolute summability and telescoping |

[Jha.lean](Jha.lean) imports both developments and assembles the real identity.
