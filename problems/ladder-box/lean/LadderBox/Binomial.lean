import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Absolute moments of a binomial difference

This file verifies the first line of (4) in `ladder-box/ladder.tex`.
The weights come from the two diagonals of the joint binomial counts
(`gapMass_eq_sum`). We work with finite real sums for all natural `n`.
-/

open Finset
namespace LadderBox
noncomputable section

/-- One side of the symmetric difference law. By symmetry the lower
index `n + t` also gives the coefficient at `n - t` for `t ≤ n`. -/
def sideMass (n t : ℕ) : ℝ := ((2 * n).choose (n + t) : ℝ) / 4 ^ n

/-- Probability of a tie. -/
def tieMass (n : ℕ) : ℝ := ((2 * n).choose n : ℝ) / 4 ^ n

/-- The law of the absolute difference of two independent fair binomial
counts, after combining both signs. -/
def gapMass (n t : ℕ) : ℝ := if t = 0 then tieMass n else 2 * sideMass n t

def gapMoment (n j : ℕ) : ℝ :=
  ∑ t ∈ range (n + 1), (t : ℝ) ^ j * gapMass n t

private theorem side_step {n t : ℕ} (ht : t ≤ n) :
    ((n : ℝ) + t + 1) * sideMass n (t + 1) = ((n : ℝ) - t) * sideMass n t := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq (2 * n) (n + t))
  rw [show 2 * n - (n + t) = n - t by omega, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub ht,
      Nat.cast_add, Nat.cast_add, Nat.cast_one] at h
  rw [sideMass, sideMass, ← Nat.add_assoc, ← mul_div_assoc, ← mul_div_assoc,
      mul_comm (_ + 1), h, mul_comm (_ - _)]

/-- Discrete summation by parts on the nonnegative half of the binomial law. -/
theorem gap_telescope (n : ℕ) (Q : ℝ → ℝ) :
    (∑ t ∈ range (n + 1), (Q t * (n + (t : ℝ)) - Q (t + 1) * (n - (t : ℝ))) *
        sideMass n t) = Q 0 * n * tieMass n := by
  let F (t : ℕ) := Q t * ((n : ℝ) + t) * sideMass n t
  calc
    _ = ∑ t ∈ range (n + 1), (F t - F (t + 1)) := by
      refine sum_congr rfl ?_
      intro t ht
      simp only [F, Nat.cast_add, Nat.cast_one, ← add_assoc, sub_mul, mul_assoc,
        side_step (Nat.le_of_lt_succ (mem_range.mp ht))]
    _ = F 0 - F (n + 1) := sum_range_sub' _ _
    _ = _ := by
      simp [F, sideMass, tieMass,
        Nat.choose_eq_zero_of_lt (show 2 * n < n + (n + 1) by omega)]

private theorem eval_gapMoment (n j : ℕ) (hj : j ≠ 0) (Q : ℝ → ℝ)
    (hQ : ∀ t : ℝ, Q t * (n + t) - Q (t + 1) * (n - t) = t ^ j * 2) :
    gapMoment n j = Q 0 * n * tieMass n := by
  rw [gapMoment, ← gap_telescope]
  refine sum_congr rfl fun t _ => ?_
  rw [hQ]
  by_cases ht : t = 0 <;> simp [gapMass, ht, zero_pow hj, mul_assoc]

/-- Equation (4), first absolute moment. -/
theorem gapMoment_one (n : ℕ) : gapMoment n 1 = n * tieMass n := by
  simpa using eval_gapMoment n 1 (by decide) (fun _ => 1) (fun _ => by ring)

/-- Equation (4), third absolute moment. The quadratic multiplier
gives a direct telescoping proof with no loop-order induction. -/
theorem gapMoment_three (n : ℕ) : gapMoment n 3 = (n : ℝ) ^ 2 * tieMass n := by
  rw [eval_gapMoment n 3 (by decide) (fun t => t ^ 2 - t + n) (fun _ => by ring)]
  ring

theorem gapMass_zero (n : ℕ) : gapMass n 0 = tieMass n := if_pos rfl

theorem gapMass_one (n : ℕ) :
    gapMass n 1 = 2 * n * tieMass n / (n + 1) := by
  have h := side_step (Nat.zero_le n)
  simp only [Nat.cast_zero, add_zero, sub_zero, zero_add, show sideMass n 0 = tieMass n from rfl] at h
  rw [gapMass, if_neg one_ne_zero, eq_div_iff (by positivity)]
  linear_combination 2 * h

private theorem half_sum (n : ℕ) :
    2 * (∑ t ∈ range (n + 1), sideMass n t) = 1 + tieMass n := by
  have h := Nat.sum_range_choose (2 * n)
  rw [show 2 * n + 1 = n + (n + 1) by omega, sum_range_add,
    ← sum_range_reflect _ n, pow_mul] at h
  have hv : (∑ j ∈ range n, (2 * n).choose (n - 1 - j)) =
      ∑ j ∈ range n, (2 * n).choose (n + (j + 1)) :=
    sum_congr rfl fun j hj => Nat.choose_symm_of_eq_add (by have := mem_range.mp hj; omega)
  rw [hv, sum_range_succ' _ n, add_zero, show 2 ^ 2 = (4 : ℕ) from rfl] at h
  simp only [sideMass, tieMass, div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum]
  rw [← mul_assoc, ← div_eq_mul_inv, ← div_eq_mul_inv, add_div' _ _ _ (by positivity),
    one_mul, div_left_inj' (by positivity)]
  norm_cast
  rw [sum_range_succ', add_zero, ← h, two_mul]
  ac_rfl

theorem gapMass_sum (n : ℕ) : ∑ t ∈ range (n + 1), gapMass n t = 1 := by
  have h := half_sum n
  simp only [sum_range_succ', gapMass, Nat.succ_ne_zero, if_false, if_true, ← mul_sum,
    show sideMass n 0 = tieMass n from rfl] at h ⊢
  linear_combination h

/-- Equation (4), second absolute moment. -/
theorem gapMoment_two (n : ℕ) : gapMoment n 2 = n / 2 := by
  have h := gap_telescope n (fun t => t - 1 / 2)
  have step (t : ℕ) :
      (((t : ℝ) - 1 / 2) * (n + (t : ℝ)) - (t + 1 - 1 / 2 : ℝ) * (n - (t : ℝ))) * sideMass n t =
        (t : ℝ) ^ 2 * gapMass n t - n * sideMass n t := by
    by_cases ht : t = 0 <;> simp [gapMass, ht] <;> ring
  simp only [step, sum_sub_distrib, ← mul_sum] at h
  unfold gapMoment
  linear_combination h + (n : ℝ) / 2 * half_sum n

/-- Summing the joint binomial counts on one diagonal gives the weight
used for the moments. The two counts are `k` and `k + t`. -/
theorem sideMass_eq_sum {n t : ℕ} (ht : t ≤ n) :
    sideMass n t =
      (↑(∑ k ∈ range (n - t + 1), n.choose k * n.choose (k + t)) : ℝ) / 4 ^ n := by
  rw [sideMass, Nat.choose_symm_of_eq_add (show 2 * n = n + t + (n - t) by omega),
    two_mul, Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => n.choose a * n.choose b)]
  congr 2
  exact sum_congr rfl fun k hk => congrArg (n.choose k * ·)
    (Nat.choose_symm_of_eq_add (by have := mem_range.mp hk; omega))

/-- Both diagonals contribute except at a tie. -/
theorem gapMass_eq_sum {n t : ℕ} (ht : t ≤ n) :
    gapMass n t = (if t = 0 then 1 else 2) *
      ((↑(∑ k ∈ range (n - t + 1), n.choose k * n.choose (k + t)) : ℝ) / 4 ^ n) := by
  rw [← sideMass_eq_sum ht]
  by_cases h : t = 0 <;> simp [h, gapMass, sideMass, tieMass]

theorem gapMass_nonneg (n t : ℕ) : 0 ≤ gapMass n t := by
  unfold gapMass sideMass tieMass
  split <;> positivity

end
end LadderBox
