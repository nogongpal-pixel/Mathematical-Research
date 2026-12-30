module

public import MirrorPeriods.Moments.Catalan

/-!
# Strict finite differences of the scaled Catalan sequence
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

open PowerSeries
namespace Half

theorem ratio_B (m : ℕ) :
    ((2:ℝ)*m+6) * coeff (m+1) B = ((2:ℝ)*m+3) * coeff m B := by
  rw [coeff_B, coeff_B, Nat.cast_succ, show (2:ℝ)*m+6 = 2*((m:ℝ)+1+2) by ring,
    mul_assoc, mul_div_cancel₀ _ (by positivity), ← mul_div_assoc, eq_div_iff (by positivity)]
  have he := recurrence (m+1)
  rw [Nat.cast_succ] at he
  linear_combination 4*he

theorem diff_ratio (k m : ℕ) :
    ((2:ℝ)*m+2*k+6) * diff B (m+1) k = ((2:ℝ)*m+3) * diff B m k := by
  induction k generalizing m with
  | zero => simpa only [diff, Nat.cast_zero, mul_zero, add_zero] using ratio_B m
  | succ k ih =>
    rw [diff, diff, Nat.cast_succ]
    have he := ih (m+1)
    rw [Nat.cast_succ] at he
    linear_combination ih m - he

theorem diff_pos (k m : ℕ) : 0 < diff B m k := by
  induction k with
  | zero =>
    rw [diff, coeff_B]
    exact div_pos (mul_pos (by norm_num) (F_pos _)) (by positivity)
  | succ k ih =>
    rw [diff, sub_pos]
    apply (mul_lt_mul_iff_right₀ (show (0:ℝ) < 2*m+2*k+6 by positivity)).mp
    exact (diff_ratio k m).trans_lt (mul_lt_mul_of_pos_right
      (by linarith only [Nat.cast_nonneg (α := ℝ) k]) ih)

theorem positive : Strict (unitMap [1/2]) := by
  exact fun i j => by simpa only [← catalan, A, entry] using diff_pos j i

end Half
end MirrorPeriods.Moments
