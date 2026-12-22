import Four.WeightFour
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.SimpRw

/-!
# Comparing the finite Singer–Zhao sums at a primitive fourth root

The first color belongs to the largest index. For primes congruent to
three modulo four the normalized labels in `Four.WeightFour` are the
ordinary residues. We can therefore evaluate the colors after sorting
the indices by residue.
-/
namespace Four.SZ
open Finset Four.WeightFour

/-- The uncolored double sum, with the square on the smaller index. -/
def U (K : Type*) [Field K] (p : ℕ) : K :=
  ∑ j ∈ Ico 1 p, ∑ k ∈ Ico (j + 1) p, 1 / ((j : K)^2 * (k : K))

/-- The three colors have exponents `u, v, w` in descending order of the indices. -/
def T (p : ℕ) {K : Type*} [Field K] (i : K) (u v w : ℕ) : K :=
  ∑ j ∈ Ico 1 p, ∑ k ∈ Ico (j + 1) p, ∑ l ∈ Ico (k + 1) p,
    i^(u * l + v * k + w * j) / ((j : K) * (k : K) * (l : K))

variable {p : ℕ} {K : Type*} [Field K]

private lemma sum_labels (p : ℕ) (S : Finset ℕ) (F : ℕ → ℕ → K) :
    (∑ a ∈ range 4, ∑ j ∈ S with rho p j = a, F a j) =
    ∑ j ∈ S, F (rho p j).val j := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single_of_mem (rho p j).val (mem_range.mpr (ZMod.val_lt _))]
  · rw [ZMod.natCast_zmod_val, if_pos rfl]
  · intro a ha ne
    refine if_neg fun h => ne ?_
    rw [h, ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp ha)]

private lemma residue_phase (h4 : p % 4 = 3) {i : K} (hi : i^2 = -1) (u j : ℕ) :
    i ^ (u * (rho p j).val) = i ^ (u * j) := by
  have hp : -(p : ZMod 4) = 1 := by
    rw [← ZMod.natCast_zmod_val (p : ZMod 4), ZMod.val_natCast, h4]
    decide
  have hi₄ : i^4 = 1 := by rw [show 4 = 2 * 2 by decide, pow_mul, hi, neg_sq, one_pow]
  rw [rho, hp, one_mul, ZMod.val_natCast, mul_comm u, pow_mul,
      ← pow_eq_pow_mod j hi₄, ← pow_mul, mul_comm j]

variable [Fact p.Prime] [Algebra (ZMod p) K]

/-- A partition by residues without a congruence restriction on the prime. -/
theorem U_expand :
    U K p = ∑ r ∈ range 4, ∑ s ∈ range 4, algebraMap (ZMod p) K (H2 p 2 1 r s) := by
  simp only [U, H2, map_sum, map_div₀, map_one, map_mul, map_pow, map_natCast, pow_one]
  conv_rhs =>
    enter [2, r]
    rw [sum_comm]
  simp_rw [sum_labels]

/-- Partition by the residues of the three indices, preserving the order of the colors. -/
theorem T_expand (h4 : p % 4 = 3) {i : K} (hi : i^2 = -1) (u v w : ℕ) :
    T p i u v w = ∑ r ∈ range 4, ∑ s ∈ range 4, ∑ t ∈ range 4,
      i^(u * t + v * s + w * r) * algebraMap (ZMod p) K (H3 p 1 1 1 r s t) := by
  simp only [T, H3, map_sum, map_div₀, map_one, map_mul, map_natCast, pow_one, mul_sum]
  conv_rhs =>
    enter [2, r, 2, s]
    rw [sum_comm]
  conv_rhs =>
    enter [2, r]
    rw [sum_comm]
  conv_rhs =>
    enter [2, r, 2, j, 2, s]
    rw [sum_comm]
  simp_rw [sum_labels]
  simp only [pow_add, residue_phase h4 hi, div_eq_mul_inv, one_mul]

end Four.SZ
