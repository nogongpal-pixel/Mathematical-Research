module

public import MirrorPeriods.Moments.Series
public import MirrorPeriods.Moments.Expansion

/-!
# A zero-mean kernel transforms to a single geometric term
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

open PowerSeries

def transform (p : ℕ → ℝ) (n : ℕ) (q : ℝ) (f : ℕ → ℝ) : PS :=
  ∑ i ∈ range (n+1), C (p i * f i) * geo (q^i)

variable {p : ℕ → ℝ} {n j : ℕ} {q z : ℝ}

theorem coeff_transform (p : ℕ → ℝ) (n : ℕ) (q : ℝ) (f : ℕ → ℝ) (m : ℕ) :
    coeff m (transform p n q f) = ∑ i ∈ range (n+1), p i * f i * (q^i)^m := by
  simp only [transform, map_sum, coeff_C_mul, coeff_geo]

theorem const_transform (p : ℕ → ℝ) (n : ℕ) (q : ℝ) (f : ℕ → ℝ) :
    constantCoeff (transform p n q f) = dot p n f 1 := by simp [transform, dot]

theorem const_transform_pos (hp : Ratios p) (n : ℕ) (q : ℝ) :
    0 < constantCoeff (transform p n q 1) := by
  simpa only [const_transform] using dot_pos hp (f := 1) (fun _ => one_ne_zero) n

theorem transform_step (hz : Gap q z j) (m : ℕ) (p : ℕ → ℝ) (n : ℕ) :
    coeff (m+1) (transform p n q (kernel q z)) - z * coeff m (transform p n q (kernel q z)) =
      -(z * coeff m (transform p n q 1)) := by
  simp only [coeff_transform, Pi.one_apply, mul_one, mul_sum, ← sum_sub_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [pow_succ, kernel]
  field_simp [sub_ne_zero.mpr (hz.ne i)]
  ring

theorem transform_remove (hz : Gap q z j) (he : dot p n (kernel q z) 1 = 0) :
    line z * transform p n q (kernel q z) = (line z - 1) * transform p n q 1 := by
  refine PowerSeries.ext fun m => ?_
  cases m
  · simp [coeff_zero_eq_constantCoeff_apply, const_transform, he]
  rw [coeff_line, transform_step hz, sub_mul, one_mul, map_sub, coeff_line, sub_right_comm,
    sub_self, zero_sub]

theorem transform_kernel (hz : Gap q z j) (he : dot p n (kernel q z) 1 = 0) :
    transform p n q (kernel q z) = (1 - geo z) * transform p n q 1 := by
  have h := congrArg (geo z * ·) (transform_remove hz he)
  simpa only [← mul_assoc, mul_sub, mul_comm (geo z) (line z), line_geo, one_mul, mul_one] using h

end MirrorPeriods.Moments
