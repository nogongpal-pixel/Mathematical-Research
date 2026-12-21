import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Conditional moments in (4). On the diagonal `p = k + h`,
`n.choose (k+h) = n.choose (n-h-k)`. The common factor from sorting
and the two fair binomial laws cancels in the conditional mean. -/

open Finset
namespace LadderBox
noncomputable section

/-- Unnormalized joint mass of the counts `k` and `k+h`. -/
def diagWeight (n h k : ℕ) : ℝ := (n.choose k : ℝ) * n.choose (k+h)

/-- The conditional moment of `S = k+p-n` for the fixed gap `h`. -/
def condMoment (n h j : ℕ) : ℝ :=
  (∑ k ∈ range (n-h+1), (2*(k : ℝ)+h-n)^j * diagWeight n h k) /
    ∑ k ∈ range (n-h+1), diagWeight n h k

theorem diagWeight_sum {n h : ℕ} (hh : h ≤ n) :
    ∑ k ∈ range (n-h+1), diagWeight n h k = ((2*n).choose (n-h) : ℝ) := by
  rw [two_mul, Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => n.choose a * n.choose b), Nat.cast_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  rw [diagWeight, Nat.cast_mul, Nat.choose_symm_of_eq_add
    (show n = k+h + (n-h-k) by omega)]

/-- Reflection of a diagonal sends `S` to `-S`. -/
theorem condMoment_odd {n h j : ℕ} (hh : h ≤ n) (hj : Odd j) :
    condMoment n h j = 0 := by
  let f (k : ℕ) := (2*(k : ℝ)+h-n)^j * diagWeight n h k
  have symm : (∑ k ∈ range (n-h+1), f k) = -∑ k ∈ range (n-h+1), f k := by
    rw [← sum_neg_distrib]
    refine (sum_range_reflect f _).symm.trans (sum_congr rfl ?_)
    intro k hk
    have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
    simp only [f, diagWeight, Nat.add_sub_cancel, Nat.cast_sub hk', Nat.cast_sub hh]
    rw [Nat.choose_symm_of_eq_add (show n = (n-h-k) + (k+h) by omega),
        Nat.choose_symm_of_eq_add (show n = (n-h-k+h) + k by omega),
        show 2*((n : ℝ)-h-k)+h-n = -(2*(k : ℝ)+h-n) by ring, hj.neg_pow]
    ring
  have van : ∑ k ∈ range (n-h+1), f k = 0 := by linear_combination symm / 2
  exact (congrArg (· / ∑ k ∈ range (n-h+1), diagWeight n h k) van).trans (zero_div _)

theorem condMoment_one {n h : ℕ} (hh : h ≤ n) : condMoment n h 1 = 0 :=
  condMoment_odd hh ⟨0, rfl⟩

theorem condMoment_three {n h : ℕ} (hh : h ≤ n) : condMoment n h 3 = 0 :=
  condMoment_odd hh ⟨1, rfl⟩

private theorem choose_step_real {n k : ℕ} (hk : k ≤ n) :
    (n.choose (k+1) : ℝ) * (k+1 : ℝ) = (n.choose k : ℝ) * (n-k : ℝ) := by
  have hs := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n k)
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk] using hs

/-- Detailed balance for two adjacent entries of a fixed diagonal. -/
theorem diagWeight_step {n h k : ℕ} (hk : k+h ≤ n) :
    diagWeight n h (k+1) * ((k : ℝ)+1) * (k+h+1 : ℝ) =
      diagWeight n h k * ((n : ℝ)-k) * (n-(k+h) : ℝ) := by
  unfold diagWeight
  rw [show k+1+h = k+h+1 by omega]
  have hs := choose_step_real hk
  rw [Nat.cast_add] at hs
  calc
    _ = ((n.choose (k+1) : ℝ) * (k+1 : ℝ)) *
        ((n.choose (k+h+1) : ℝ) * (k+h+1 : ℝ)) := by ring
    _ = _ := by rw [choose_step_real (show k ≤ n by omega), hs]; ring

/-- The quadratic moment identity before dividing by the diagonal mass. -/
theorem diagWeight_second {n h : ℕ} (hh : h ≤ n) :
    (∑ k ∈ range (n-h+1), (2*(k : ℝ)+h-n)^2 * diagWeight n h k) * (2*(n : ℝ)-1) =
      ((n : ℝ)^2-h^2) * ∑ k ∈ range (n-h+1), diagWeight n h k := by
  let F (k : ℕ) := diagWeight n h k * k * (k+h : ℝ) * (2*(k : ℝ)+h-n-1) * 2
  rw [← sub_eq_zero, sum_mul, mul_sum, ← sum_sub_distrib]
  calc
    _ = ∑ k ∈ range (n-h+1), (F k - F (k+1)) := by
      refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.mp hk
      simp only [F, Nat.cast_add, Nat.cast_one]
      rw [show (k : ℝ)+1+h = k+h+1 by ring, diagWeight_step (show k+h ≤ n by omega)]
      ring
    _ = F 0 - F (n-h+1) := sum_range_sub' _ _
    _ = 0 := by
      simp [F, diagWeight, Nat.choose_eq_zero_of_lt (show n < n-h+1+h by omega)]

theorem condMoment_two {n h : ℕ} (hn : 1 ≤ n) (hh : h ≤ n) :
    condMoment n h 2 = ((n : ℝ)^2-h^2)/(2*(n : ℝ)-1) := by
  have hd : 2*(n : ℝ)-1 ≠ 0 :=
    ne_of_gt (sub_pos.mpr (one_lt_mul_of_lt_of_le one_lt_two (Nat.one_le_cast.mpr hn)))
  have hs : (∑ k ∈ range (n-h+1), diagWeight n h k) ≠ 0 := by
    rw [diagWeight_sum hh]
    exact ne_of_gt (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  exact (div_eq_div_iff hs hd).mpr (diagWeight_second hh)

end
end LadderBox
