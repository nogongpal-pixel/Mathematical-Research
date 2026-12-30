module

public import MirrorPeriods.Moments.Positive
public import Mathlib.Tactic.LinearCombination

/-!
# The hypergeometric equation at a single parameter one half
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

open PowerSeries
namespace Half

abbrev entry : List ℝ := [1/2]
abbrev F := period entry
abbrev G := companion entry
abbrev H := logMap entry
abbrev A := unitMap entry

theorem F_coeff (n : ℕ) : coeff n F = poch (1/2) n := by simp [F, period, entry, prodAt]
theorem G_coeff (n : ℕ) : coeff n G = poch (1/2) n * harm (1/2) n := by
  simp [G, companion, entry, prodAt, sumAt]

theorem F_pos (n : ℕ) : 0 < coeff n F := by
  rw [F_coeff, poch]
  exact prod_pos fun i _ => by positivity

theorem recurrence (n : ℕ) :
    coeff (n+1) F * (2*((n:ℝ)+1)) = ((2:ℝ)*n+1) * coeff n F := by
  simp only [F_coeff, poch, prod_range_succ]
  field_simp
  ring

theorem companion_rec (n : ℕ) :
    coeff (n+1) G * (2*((n:ℝ)+1)) =
    ((2:ℝ)*n+1) * coeff n G + 2*(coeff n F - coeff (n+1) F) := by
  simp only [G_coeff, F_coeff, poch, harm, prod_range_succ, sum_range_succ]
  field_simp
  ring

theorem period_eq : 2 * ((1-X)*θ F) = X*F := by
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    simp [sub_mul, coeff_succ_X_mul, coeff_θ]
    linarith only [recurrence n]

theorem companion_eq : 2 * ((1-X)*θ G) = X*G + 2*(1-(1-X)*F) := by
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply, F]
  | succ n =>
    simp [sub_mul, coeff_succ_X_mul, coeff_θ, coeff_one]
    linarith only [companion_rec n]

end Half
end MirrorPeriods.Moments
