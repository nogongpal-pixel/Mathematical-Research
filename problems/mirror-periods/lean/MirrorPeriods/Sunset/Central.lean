module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Bounds for the normalized central binomial coefficients
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Sunset

def row (m k : ℕ) : ℝ := (m.choose k : ℝ) / 2^m

def central (m : ℕ) : ℝ := ((2*m).choose m : ℝ) / 4^m

theorem central_next (m : ℕ) :
    central (m+1) = central m * ((2*m + 1) / (2*m + 2) : ℝ) := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.succ_mul_centralBinom_succ m)
  simp only [Nat.centralBinom_eq_two_mul_choose, Nat.cast_mul, Nat.cast_add,
    Nat.cast_ofNat, Nat.cast_one] at h
  rw [central, central, pow_succ]
  field_simp
  linarith

theorem central_sq (m : ℕ) : central m ^ 2 ≤ 1 / (3*m + 1 : ℝ) := by
  induction m with
  | zero => norm_num [central]
  | succ m ih =>
    rw [central_next, mul_pow, Nat.cast_succ]
    refine (mul_le_mul_of_nonneg_right ih (sq_nonneg _)).trans ?_
    field_simp
    linarith only [Nat.cast_nonneg (α := ℝ) m]

theorem central_nn (m : ℕ) : 0 ≤ central m :=
  div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg 4) _)

theorem central_diff (m : ℕ) :
    central m - central (m+1) = central m / (2 * (m+1:ℝ)) := by
  rw [central_next]
  field_simp
  ring

theorem central_decr (m : ℕ) : central (m+1) ≤ central m :=
  sub_nonneg.mp ((central_diff m).symm ▸
    div_nonneg (central_nn m) (mul_nonneg zero_le_two (add_nonneg (Nat.cast_nonneg m) zero_le_one)))

theorem row_symm {m k : ℕ} (h : k ≤ m) : row m (m-k) = row m k := by
  rw [row, row, Nat.choose_symm h]

theorem row_div (m k : ℕ) :
    row m k / (k+1:ℝ) = 2 * row (m+1) (k+1) / (m+1:ℝ) := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.add_one_mul_choose_eq m k)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
  rw [row, row, pow_succ]
  field_simp
  linarith

theorem row_sq_sum (m : ℕ) : ∑ k ∈ range (m+1), row m k ^ 2 = central m := by
  simp only [row, central, div_eq_mul_inv, mul_pow, inv_pow, ← sum_mul,
    ← Nat.cast_pow, ← Nat.cast_sum, Nat.sum_range_choose_sq]
  rw [← pow_mul, mul_comm m 2, pow_mul]
  norm_num

theorem row_sq_shift (m : ℕ) : ∑ k ∈ range (m+1), row (m+1) (k+1) ^ 2 ≤ central m := by
  have h := row_sq_sum (m+1)
  rw [sum_range_succ'] at h
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (h.le.trans (central_decr m))

theorem central_square_bound (k : ℕ) :
    central k ^ 2 ≤ (1/3) * (1/(k+1:ℝ)) + (2/3) * (1/(k+1:ℝ))^2 := by
  refine (central_sq k).trans ?_
  field_simp
  linarith only [Nat.cast_nonneg (α := ℝ) k]

theorem row_weighted (m k : ℕ) :
    row m k ^ 2 * central k ^ 2 ≤
      (row m k ^ 2 + row (m+1) (k+1)^2) * (1/(3*(m+1:ℝ))) +
       row (m+1) (k+1)^2 * (8/(3*(m+1:ℝ)^2)) := by
  refine (mul_le_mul_of_nonneg_left (central_square_bound k) (sq_nonneg _)).trans ?_
  have e : row m k * (1 / (k+1:ℝ)) = 2 * row (m+1) (k+1) / (m+1:ℝ) := by
    rw [← mul_div_assoc, mul_one, row_div]
  rw [mul_add, mul_left_comm _ (1/3), mul_left_comm _ (2/3), ← mul_pow, e, sq (row m k),
    mul_assoc (row m k), e]
  field_simp
  linarith only [mul_nonneg (add_nonneg (Nat.cast_nonneg (α := ℝ) m) zero_le_one)
    (sq_nonneg (row m k - row (m+1) (k+1)))]

/-- Four-step moments, normalized by the fourth power of the binomial denominator. -/
def domb (m : ℕ) : ℝ :=
  ∑ k ∈ range (m+1), row m k ^ 2 * (central k * central (m-k))

theorem domb_nn (m : ℕ) : 0 ≤ domb m :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (mul_nonneg (central_nn _) (central_nn _))

theorem domb_le (m : ℕ) :
    domb m ≤ ∑ k ∈ range (m+1), row m k ^ 2 * central k^2 := by
  have h : (∑ k ∈ range (m+1), row m k ^ 2 * central (m-k)^2) =
      ∑ k ∈ range (m+1), row m k ^ 2 * central k^2 := by
    refine Eq.trans ?_ (sum_range_reflect (fun k => row m k ^ 2 * central k^2) _)
    refine sum_congr rfl fun k hk => ?_
    rw [Nat.add_sub_cancel, row_symm (mem_range_succ_iff.mp hk)]
  rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left zero_lt_two]
  rw [mul_sub, two_mul, domb, mul_sum]
  nth_rw 1 [← h]
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_nonneg fun k _ => ?_
  linarith only [mul_nonneg (sq_nonneg (row m k)) (sq_nonneg (central k - central (m-k)))]

theorem domb_bound (m : ℕ) :
    domb m ≤ (4/3 + 16/(3*(m+1:ℝ))) * (central m - central (m+1)) := by
  refine (domb_le m).trans ((sum_le_sum (fun k _ => row_weighted m k)).trans ?_)
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_add_distrib, row_sq_sum, central_diff]
  refine (add_le_add
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl (row_sq_shift m)) ?_)
    (mul_le_mul_of_nonneg_right (row_sq_shift m) ?_)).trans_eq ?_
  case refine_3 =>
    field_simp
    ring
  all_goals positivity

theorem domb_tail_bound (m : ℕ) (hm : 6 ≤ m) :
    domb m ≤ 44/21 * (central m - central (m+1)) := by
  refine (domb_bound m).trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (central_decr m)))
  field_simp
  have hmr : (6:ℝ) ≤ m := by exact_mod_cast hm
  linarith

theorem domb_partial_six (N : ℕ) :
    ∑ m ∈ range (N+6), domb m + 44/21 * central (N+6) ≤ 128845/65536 := by
  induction N with
  | zero => norm_num [domb, sum_range_succ, row, central, Nat.choose]
  | succ n ih =>
    rw [Nat.succ_add, sum_range_succ]
    linarith only [ih, domb_tail_bound (n+6) (Nat.le_add_left _ _)]

theorem domb_partial (N : ℕ) :
    ∑ m ∈ range N, domb m ≤ 128845 / 65536 := by
  have h := sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_right N 6))
    (fun m _ _ => domb_nn m)
  linarith only [h, domb_partial_six N, central_nn (N+6)]

end MirrorPeriods.Sunset
