module

public import MirrorPeriods.Moments.Series
public import Mathlib.Tactic.Linarith

/-!
# Hausdorff inequalities for formal series
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

open PowerSeries

def diff (f : PS) : ℕ → ℕ → ℝ
  | m, 0 => coeff m f
  | m, k+1 => diff f m k - diff f (m+1) k

def Hausdorff (f : PS) : Prop := ∀ m k, 0 ≤ diff f m k
def Strict (f : PS) : Prop := ∀ m k, 0 < diff f m k

variable {f g : PS} {x y : ℝ}

theorem diff_add (f g : PS) (m k : ℕ) :
    diff (f+g) m k = diff f m k + diff g m k := by
  induction k generalizing m with
  | zero => exact map_add (coeff m) f g
  | succ k ih => rw [diff, ih, ih, diff, diff, add_sub_add_comm]

theorem diff_C (x : ℝ) (f : PS) (m k : ℕ) :
    diff (C x * f) m k = x * diff f m k := by
  induction k generalizing m with
  | zero => exact coeff_C_mul _ _ _
  | succ k ih => rw [diff, ih, ih, diff, mul_sub]

theorem diff_geo (x : ℝ) (m k : ℕ) :
    diff (geo x) m k = x^m * (1-x)^k := by
  induction k generalizing m with
  | zero => simp [diff]
  | succ k ih =>
    rw [diff, ih, ih, pow_succ, pow_succ]
    ring

theorem geo_zero : geo 0 = 1 := by simpa [line] using line_geo 0

theorem hausdorff_geo (hx : 0 ≤ x) (hx' : x ≤ 1) : Hausdorff (geo x) := by
  intro m k
  simpa only [diff_geo] using mul_nonneg (pow_nonneg hx m) (pow_nonneg (sub_nonneg.mpr hx') k)

theorem Hausdorff.linear (hf : Hausdorff f) (hg : Hausdorff g)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : Hausdorff (C x * f + C y * g) := by
  intro m k
  simpa only [diff_add, diff_C] using add_nonneg (mul_nonneg hx (hf m k)) (mul_nonneg hy (hg m k))

end MirrorPeriods.Moments
