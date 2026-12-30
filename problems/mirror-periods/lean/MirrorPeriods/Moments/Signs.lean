module

public import MirrorPeriods.Moments.Scaling

/-!
# Exact sign pattern of all transformed rows, including Krattenthaler–Rivoal 1.9
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

open PowerSeries

def row (f : PS) (m k : ℕ) := coeff m ((X-1)^k * f)

variable {f : PS} {m k : ℕ}

theorem row_first (f : PS) (k : ℕ) :
    row f 0 (k+1) = -row f 0 k := by
  simp [row, coeff_zero_eq_constantCoeff_apply, pow_succ', mul_assoc]

theorem row_step (f : PS) (m k : ℕ) :
    row f (m+1) (k+1) = row f m k - row f (m+1) k := by
  simp only [row, pow_succ', mul_assoc, sub_mul, one_mul, map_sub, coeff_succ_X_mul]

theorem row_diff (f : PS) (m k : ℕ) : row f (m+k) k = diff f m k := by
  induction k generalizing m with
  | zero => simp [diff, row]
  | succ k ih =>
    rw [← add_assoc, row_step, ih, add_right_comm, ih, diff]

theorem Strict.late (h : Strict f) (hm : k ≤ m) : 0 < row f m k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm, row_diff]
  exact h _ _

theorem Strict.early (h : Strict f) (hm : m ≤ k) : 0 < (-1:ℝ)^(k-m) * row f m k := by
  induction k generalizing m with
  | zero => simp [Nat.eq_zero_of_le_zero hm, h.late le_rfl]
  | succ k ih =>
    rcases hm.eq_or_lt with rfl | hl
    · simp [h.late le_rfl]
    cases m with
    | zero =>
      simpa only [Nat.sub_zero, pow_succ, row_first, mul_neg_one, neg_mul_neg] using
        ih (m := 0) (Nat.zero_le _)
    | succ m =>
      rw [Nat.succ_sub_succ_eq_sub, row_step, mul_sub, sub_eq_add_neg]
      refine add_pos (ih (by omega)) ?_
      rw [show k-m = k-(m+1)+1 by omega, pow_succ, mul_neg_one, neg_mul, neg_neg]
      exact ih (by omega)

variable {ns : List ℕ}

/-- The full sign pattern at all positive degrees, in the notation of (1.4).
The exponent uses truncated natural subtraction. -/
theorem kr_signs (h : Admissible ns) (hm : 0 < m) (k : ℕ) :
    0 < (-1:ℝ)^(k+1-m) * coeff m ((C (scaleN ns) * X - 1)^k * qN ns) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Nat.succ_sub_succ_eq_sub, qN, canonical_transform, mul_left_comm]
  refine mul_pos (pow_pos h.scale_pos _) ?_
  rcases le_total n k with hn | hn
  · exact h.balanced.positive.early hn
  rw [Nat.sub_eq_zero_of_le hn, pow_zero, one_mul]
  exact h.balanced.positive.late hn

/-- Conjecture 1.9 of Krattenthaler and Rivoal, also allowing k = 0. -/
theorem kr_conjecture_1_9 (h : Admissible ns) (hm : k+1 ≤ m) :
    0 < coeff m ((C (scaleN ns) * X - 1)^k * qN ns) := by
  simpa only [Nat.sub_eq_zero_of_le hm, pow_zero, one_mul] using kr_signs h (by omega : 0 < m) k

end MirrorPeriods.Moments
