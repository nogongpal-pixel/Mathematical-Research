module

public import MirrorPeriods.Moments.Residues

/-!
# Arithmetic rescaling and the normalized logarithmic solution
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

open PowerSeries

def canonical (s : List ℝ) (c : ℝ) : PS :=
  X * exponential (rescale c (companion s) * (rescale c (period s))⁻¹)

def qN (ns : List ℕ) := canonical (parameters ns) (scaleN ns)

@[simp] theorem const_rescale (c : ℝ) (f : PS) :
    constantCoeff (rescale c f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff_apply]

theorem θ_rescale (c : ℝ) (f : PS) : θ (rescale c f) = rescale c (θ f) := by
  ext n
  rw [coeff_θ, coeff_rescale, coeff_rescale, coeff_θ, mul_assoc]

theorem rescale_exp (c : ℝ) (f : PS) (hf : constantCoeff f = 0) :
    rescale c (exponential f) = exponential (rescale c f) := by
  apply (solves_exp (show constantCoeff (rescale c f) = 0 by simp [hf])).unique
  refine ⟨by simp [const_exp f hf], by simp [θ], ?_⟩
  rw [θ_rescale, θ_rescale, θ_exp f hf, map_mul, mul_comm]

theorem canonical_eq (s : List ℝ) (c : ℝ) :
    canonical s c = X * rescale c (unitMap s) := by
  rw [unitMap, rescale_exp _ _ (logMap_zero s), canonical]
  congr 2
  apply Eq.symm ∘ (PowerSeries.eq_mul_inv_iff_mul_eq (by simp)).mpr
  rw [← map_mul, logMap_mul]

theorem canonical_transform (s : List ℝ) (c : ℝ) (m k : ℕ) :
    coeff (m+1) ((C c * X - 1)^k * canonical s c) =
      c^m * coeff m ((X-1)^k * unitMap s) := by
  rw [canonical_eq, mul_left_comm, coeff_succ_X_mul, ← coeff_rescale]
  simp only [map_mul, map_pow, map_sub, map_one, rescale_X]

end MirrorPeriods.Moments
