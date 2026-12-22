# Checking the hook inequalities

Lean 4.24.0 and Mathlib v4.24.0 at f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
The included Lake manifest pins transitive dependencies. Use a machine with
Lean's elan toolchain manager, Git and Bash. In this directory, run

```sh
lake exe cache get
lake env bash check.sh
```

The first command downloads the dependencies and Mathlib cache. The second
builds the sources in dependency order, prints the types and axiom sets,
and replays the eight named targets with their dependencies. It generates
local .olean files. No prebuilt project objects are needed. The two recorded
runs used the same installed version and Mathlib cache. The second used a
fresh project directory and the Lake environment. Both use Lean's own kernel,
not two different proof checkers.

## What the theorems say

- `Hook.congr_mean` bounds the error by a constant times p(n) for a fixed
  modulus, set and length. `Hook.growth` proves p(n)/U(n) tends to zero.
- `Hook.congr_limit` and `Hook.congr_ratio` prove the unconditional product-side
  limits when 1 is an allowed part, with standard representatives of the residues.
- `Hook.rogers_ramanujan` assumes `Hook.RR_one` from Dhar, Kim, Kim and Yee,
  arXiv:2603.01112v1, Theorems 1.3 and 1.4.
- `Hook.little_gollnitz` assumes `Hook.LG_one` from Theorems 1.6 and 1.7.
- `Hook.rr_limsup` and `Hook.lg_limsup` give quantitative bounds under
  the same respective hypotheses. The formal ratios use Lean's convention
  for division by zero. The positive limiting denominator after normalization
  ensures eventual positivity, so this convention does not affect the limits.

The two named inputs are explicit propositions about one-hook ratios, printed
in full by Audit.lean. Their proofs are external. No extra axiom or proof
placeholder supplies these inputs in the code.

## Reading the files

1. Base and Counts define the periodic data, mean estimate and row recursion.
2. Comb, Cells, Indexing and Bridge connect multisets to the individual cells
   and establish enumeration by arm length, residue and progression index.
3. Progression and Transfer implement the block comparison and induction on
   height plus the number of shorter allowed sizes.
4. Reservoir, Many, Large, Normal and Growth prove the cumulative estimate.
   The code and paper both use the threshold (K+1)KH.
5. Constants uses the tangent inequality 2y−x ≤ y²/x for x>0 to implement
   the harmonic mean bound. Gap implements the distinct-row inequality.
   LogBounds compares both logarithms. Ratio, MainResult and Quantitative
   contain the final reductions.

Replay.lean is a driver. Its traversal code is not used as a proof.
It obtains the transitive dependencies, permits only propext, Classical.choice
and Quot.sound among axioms, and starts with mkEmptyEnvironment 0. After
equality and the primitive quotient command it replays declarations in module
order. It checks coverage and compares the types and proof terms of the targets.
The use of partial recursion in this driver is confined to collecting declarations.
