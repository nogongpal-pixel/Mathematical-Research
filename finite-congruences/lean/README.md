# Finite congruences in Lean

**Model ID:** GPT-6 (exact ID unavailable)

OpenAI Codex generated this project. It accompanies
*Cyclotomic congruences, prime-power truncations and colored harmonic sums*.
The statements describe exactly what was verified. There are no custom
axioms or admitted proofs. Some results are implications from explicit
mathematical hypotheses.

## Reproduction

Install Git, Bash, elan and the toolchain named in `lean-toolchain`.
In this directory run

```sh
lake exe cache get
bash check.sh
```

The first step downloads dependencies and Mathlib's compiled library.
The manifest pins Mathlib v4.24.0 to commit
`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. Keep the manifest.
The test prints the types and axioms of the selected theorems, then
imports the library and rechecks the union of their dependencies.
To check a single theorem after the build, for example, use

```sh
lake env lean -s 65536 --run Replay.lean Four.NiPoly Four.Ni.ni_3_1
```

`Replay.lean` starts with an empty environment at trust level zero,
replays equality, installs the primitive quotient declaration and
replays the transitive closure. It checks that the types and target
proof terms agree with the imported ones. Permitted axioms are
`propext`, `Classical.choice` and `Quot.sound`. Computations in
certificates use `decide +kernel`. The replay uses the same Lean
kernel as the compiler. It is not an independent proof assistant.
The check of formal terms does not establish priority or that a
translation of a conjecture is the only possible reading.

## Proof map

| Manuscript | Selected declarations in namespace Four | Coverage |
| --- | --- | --- |
| Theorem 2.1 | Ni.ni_conjecture, Ni.ni_3_1, Ni.ni_even | Complete. For odd m, the double sum in the quotient ring vanishes and its cleared integer polynomial is divisible by the square. For even m the theorem includes the unit assertion for the factor moved across the equality. |
| Proposition 3.3 and odd example | Counter.counterexample12, Counter.counterexample27 | Complete. For d=5 and r=1 both truncations fail divisibility by [n] after cancellation in each case. |
| Theorem 3.1 | GS.fourth_power, GS.prime_specialization | Complete for both upper bounds. Lean proves divisibility of the reduced polynomial numerator by $\Phi_n(q)^4$ and, for $n=p$ prime at $q=1$, of the reduced integer numerator by $p^4$. |
| Lemma 4.2 | Tower.finite_rows | Complete finite identities for all N. Tower.centered_quotients and Tower.entries_nonzero check the neighboring quotients and nonvanishing. |
| Theorem 4.1 | Tower.PrimePower.jha_prime_powers | Complete in the separate prime-power project. All three rational congruences hold for primes $p>5$ and $r\ge1$. The project proves the prime-level evaluations, including the Bernoulli coefficient, and lifts them to every exponent. |
| Theorem 5.1 | Weight.weight_three_zmod | Complete for primes p>7 with p ≡ 3 mod 4 under the displayed residue convention. [SZ.weight_three_seven](Four/SZDelta.lean) checks the regular formula at $p=7$. |
| Proposition 5.3 | SZ.delta_eq, SZ.comparison, SZ.comparison_iff, SZ.singer_zhao, SZ.finite_field | The residual identity and equivalence hold at $i^2=-1$ for the same primes as Theorem 5.1. The colored identity holds at any such root, and a primitive root exists in the field of order $p^2$. |
| Theorem 6.1 | WeightFour.jha_weight_four, WeightFour.weight_four, WeightFour.weight_four_original | Complete for every prime p>5. Includes the input proofs, both residue conventions and the projected ranks. |

`targets.txt` is the replay list. The full archive also provides
the exact integer elimination scripts and a check of all 373 column
definitions against the generating code.

## Weight three and the Singer–Zhao comparison

[The double and triple sums](Four/SZBridge.lean) use increasing indices. The first color acts on the largest index. [SZDelta](Four/SZDelta.lean) identifies the residual with the formula in ordinary residue classes. [SZData](Four/SZData.lean) and [SZRows](Four/SZRows.lean) check two integer certificates and the 108 distinct relations they use. [SZFourier](Four/SZFourier.lean) reconstructs the colored expression coefficient by coefficient.

[SZMain](Four/SZMain.lean) proves $S=576(1-i)\Delta$ directly, cancels the nonzero factor and applies the weight-three theorem to obtain the identity. [SZField](Four/SZField.lean) proves existence in the field of order $p^2$. This comparison concerns only the primitive component. The Python computation of the minor is supplementary. In the complete archive, run the following from its root to check both generated Lean files.

~~~sh
python3 -B check/export_singer.py --check
~~~

## Guo–Schlosser fourth powers

[GSMain](Four/GSMain.lean) states the general theorem and its prime specialization.
The two further targets, <code>GS.conjecture_one_fourth</code> and
<code>GS.conjecture_two_fourth</code>, cover the second cases of Conjectures 1
and 2 with $r=1$ and $r=-1$ respectively. The last argument of
[`qSum`](Four/GSDefs.lean) is the number of terms, so an inclusive
upper bound $B$ corresponds to $B+1$.

[GSArith](Four/GSArith.lean) and [GSGasper](Four/GSGasper.lean) derive the
parameter conditions for interpolation. [GSJet](Four/GSJet.lean) constructs
the logarithmic coordinate in $\mathbb Q[q]/(\Phi_n(q)^4)$.
[GSApply](Four/GSApply.lean) supplies the lifted summands for
<code>Expansion.both_of_field</code>, and [GSConcrete](Four/GSConcrete.lean)
deduces the divisibility in $\mathbb Q[q]$. [GSAtOne](Four/GSAtOne.lean)
clears denominators for the specialization, and [GSPrime](Four/GSPrime.lean)
uses $\Phi_p(1)=p$.

## Prime powers

The checker in this directory includes the earlier conditional transfer lemma, <code>Tower.factorial_towers</code>. The full proof of Theorem 4.1 has a dedicated [source directory](https://github.com/nogongpal-pixel/Mathematical-Research/tree/main/problems/jha-prime-powers/lean) and [replay record](https://github.com/nogongpal-pixel/Mathematical-Research/blob/main/problems/jha-prime-powers/verification.txt). The two B archives include the dedicated project as a subdirectory of this Lean project. In either extracted archive, run the following from the directory containing this README.

~~~sh
cd prime-powers
lake exe cache get
bash check.sh
~~~

In a repository clone, run the dedicated checker from <code>problems/jha-prime-powers/lean</code>. The final theorem alone depends on 22,045 declarations. The six-target audit covers 22,054 declarations including the dependencies shared among the targets.

## Weight four

Start at [W4Complete](Four/W4Complete.lean). The only mathematical
hypotheses of `Four.WeightFour.jha_weight_four` are primality and
`5 < p`. In [W4Original](Four/W4Original.lean), `Z`, `T` and `U` are
sums over strictly increasing indices with their residues modulo four.

1. [W4Ord](Four/W4Ord.lean) assembles proofs for the elementary rows
   needed by the three certificates. [W4Mobius](Four/W4Mobius.lean)
   proves the change of variable. [W4Color](Four/W4Color.lean) extracts
   its six components using both roots of the quadratic.
2. [W4Final](Four/W4Final.lean) supplies every row hypothesis of the
   integer-certificate lemmas in [WeightFour](Four/WeightFour.lean).
   This proves the three equations directly for the finite sums.
3. [W4IndependentMap](Four/W4IndependentMap.lean) defines the linear maps
   on the 240 double and triple coordinates and on the 192 triple
   coordinates. [W4RankCore](Four/W4RankCore.lean) verifies the elimination
   steps. [W4IndependentRank](Four/W4IndependentRank.lean) combines them
   with explicit kernel vectors to give the ranks over the rationals and
   all prime fields with p>5. [W4IndependentSix](Four/W4IndependentSix.lean)
   proves the same ranks with all six projected operator components.

The rank calculation uses all 1,132 projected elementary rows as integer
vectors. The sum identities use 254 distinct elementary rows and four
operator components. The remaining 373-column rank and minor calculations
are separate Python checks in the full archive.
