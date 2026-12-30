module

public import MirrorPeriods.Moments.Root

/-!
# The Catalan formula in the exceptional singleton case
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

open PowerSeries
namespace Half

def B : PS := mk fun n => 4 * coeff (n+1) F / ((n:ℝ)+2)

def U : PS := 4 * (2-X-2*((1-X)*F))

theorem coeff_B (n : ℕ) : coeff n B = 4 * coeff (n+1) F / ((n:ℝ)+2) :=
  coeff_mk _ _

theorem shift_B : X*(X*B) = U := by
  refine PowerSeries.ext fun n => ?_
  match n with
  | 0 => simp [U, coeff_zero_eq_constantCoeff_apply, F]
  | 1 =>
    norm_num [U, sub_mul, coeff_X, F_coeff, poch_one, coeff_succ_X_mul]
    rw [show (2 : PS) = C (2:ℝ) from (map_ofNat _ _).symm, coeff_C, ite_eq_right one_ne_zero]
  | m+2 =>
    simp [U, sub_mul, coeff_succ_X_mul, coeff_B, coeff_X]
    rw [show (2 : PS) = C (2:ℝ) from (map_ofNat _ _).symm, coeff_C, ite_eq_right (by omega),
      div_eq_iff (by positivity)]
    have he := recurrence (m+1)
    rw [Nat.cast_succ] at he
    linear_combination 4*he

theorem θ_two : θ 2 = 0 := by
  rw [show (2 : PS) = C (2:ℝ) from (map_ofNat _ _).symm, θ_C]

theorem θ_four : θ 4 = 0 := by
  rw [show (4 : PS) = C (4:ℝ) from (map_ofNat _ _).symm, θ_C]

theorem θ_U : θ U = (F+1)*U := by
  simp only [U, θ_mul, θ_sub, θ_four, θ_two, θ_X, θ_one]
  linear_combination 8*square - 4*period_eq

theorem B_zero : constantCoeff B = 1 := by norm_num [B, F_coeff, poch_one]

theorem θ_B : θ B = θ H * B := by
  have he := θ_U
  rw [← shift_B, θ_mul, θ_mul X B, θ_X] at he
  apply mul_left_cancel₀ (mul_ne_zero (X_ne_zero (R := ℝ)) X_ne_zero)
  linear_combination he - X*X*B*log_eq

theorem catalan : A = B := by
  apply Solves.unique (b := θ H)
  · exact ⟨B_zero, const_θ H, θ_B⟩
  exact solves_exp (logMap_zero _)

end Half
end MirrorPeriods.Moments
