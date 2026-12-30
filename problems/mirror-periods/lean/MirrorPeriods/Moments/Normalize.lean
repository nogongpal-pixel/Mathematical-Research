module

public import MirrorPeriods.Moments.Truncation
public import MirrorPeriods.Moments.Families

/-!
# Removing the mass and mean from the logarithmic quotient
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

open PowerSeries

def quotient (F H : ℕ → ℝ) : PS := mk (fun i => F i * H i) * (mk F)⁻¹

def raw (a : ℝ) (F : ℕ → ℝ) := mk fun i => a * F i
def weightedRaw (a b : ℝ) (F H : ℕ → ℝ) := mk fun i => (b-H i) * (a * F i)

variable {q a b : ℝ} {F H : ℕ → ℝ}

theorem raw_eq (a : ℝ) (F : ℕ → ℝ) : raw a F = C a * mk F := by
  exact PowerSeries.ext fun n => by rw [raw, coeff_mk, coeff_C_mul, coeff_mk]

theorem quotient_zero (h0 : H 0 = 0) (F : ℕ → ℝ) :
    constantCoeff (quotient F H) = 0 := by simp [quotient, h0]

theorem adjusted (a b q : ℝ) (F H : ℕ → ℝ) :
    C (1-q) * (C b * raw a F - weightedRaw a b F H) =
      C a * mk (fun m => F m * ((1-q) * H m)) := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_C_mul, map_sub, coeff_C_mul, coeff_C_mul, raw, weightedRaw,
    coeff_mk, coeff_mk, coeff_mk]
  ring

theorem normalization (ha : 0 < a) (hf : F 0 = 1) (hh : H 0 = 0) (b q : ℝ) :
    mixed q (raw a F) (weightedRaw a b F H) =
    quotient F (fun m => (1-q)*H m) := by
  have hx : constantCoeff (raw a F) = a := by simp [raw, hf]
  have hy : constantCoeff (weightedRaw a b F H) = b*a := by simp [weightedRaw, hf, hh]
  have hx' : constantCoeff (raw a F) ≠ 0 := hx.trans_ne ha.ne'
  apply mul_right_cancel₀ (show raw a F ≠ 0 from fun h => hx' (by rw [h, map_zero]))
  rw [mixed, hy, hx, mul_div_cancel_right₀ _ ha.ne', mul_assoc, sub_mul,
    mul_assoc (weightedRaw _ _ _ _), PowerSeries.inv_mul_cancel _ hx', mul_one, adjusted,
    raw_eq, mul_left_comm _ (C a), quotient, mul_assoc]
  rw [PowerSeries.inv_mul_cancel _ (by simp [hf]), mul_one]

end MirrorPeriods.Moments
