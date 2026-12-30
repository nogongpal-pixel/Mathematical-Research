import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A logarithmic field with real part equal to the distance from zero
on the imaginary axis. The extension includes the corner at the origin. -/
noncomputable section
open Complex Filter
open scoped Real Topology

namespace K3.LogField

def L (z : ℂ) := ((-(2 / π) : ℝ) : ℂ) * (z * Complex.log z)

@[simp] theorem zero : L 0 = 0 := by simp [L]

theorem axis (y : ℝ) : (L ((y : ℂ) * I)).re = |y| := by
  have hp := Real.pi_ne_zero
  rcases lt_trichotomy y 0 with h|h|h
  · have ha : arg ((y : ℂ) * I) = -(π / 2) :=
      arg_eq_neg_pi_div_two_iff.mpr (by simp [h])
    simp only [L, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_im, zero_mul,
      mul_zero, mul_one, sub_zero, zero_add, add_zero, log_im, ha, abs_of_neg h]
    field_simp
    ring
  · simp [h]
  · have ha : arg ((y : ℂ) * I) = π / 2 :=
      arg_eq_pi_div_two_iff.mpr (by simp [h])
    simp only [L, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_im, zero_mul,
      mul_zero, mul_one, sub_zero, zero_add, add_zero, log_im, ha, abs_of_pos h]
    field_simp
    ring

theorem real_axis (x : ℝ) (hx : 0 < x) :
    (L (x : ℂ)).re = -(2 / π) * x * Real.log x := by
  rw [L, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, mul_re,
    ofReal_re, ofReal_im, zero_mul, sub_zero, log_re, Complex.norm_of_nonneg hx.le, mul_assoc]

private theorem diff_slit {z : ℂ} (hz : z ∈ slitPlane) : DifferentiableAt ℂ L z :=
  differentiableAt_const _ |>.mul (differentiableAt_id.mul (Complex.differentiableAt_log hz))

theorem holomorphic {z : ℂ} (hx : 0 < z.re) : DifferentiableAt ℂ L z :=
  diff_slit (mem_slitPlane_iff.mpr (Or.inl hx))

theorem norm_bound (z : ℂ) : ‖z * Complex.log z‖ ≤ |‖z‖ * Real.log ‖z‖| + ‖z‖ * π := by
  have hd := norm_le_abs_re_add_abs_im (Complex.log z)
  rw [log_re, log_im] at hd
  rw [norm_mul, abs_mul, abs_of_nonneg (norm_nonneg _), ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (hd.trans (add_le_add le_rfl (abs_arg_le_pi z))) (norm_nonneg z)

theorem cont_zero : ContinuousAt L 0 := by
  have hb : Continuous (fun z : ℂ => |‖z‖ * Real.log ‖z‖| + ‖z‖ * π) :=
    ((Real.continuous_mul_log.comp continuous_norm).abs).add
      (continuous_norm.mul continuous_const)
  have ht : Tendsto (fun z : ℂ => |‖z‖ * Real.log ‖z‖| + ‖z‖ * π) (𝓝 0) (𝓝 0) := by
    simpa using hb.tendsto 0
  have h : ContinuousAt (fun z : ℂ => z * Complex.log z) 0 := by
    rw [ContinuousAt, zero_mul, tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => norm_nonneg _) norm_bound
  exact continuousAt_const.mul h

theorem cont : ContinuousOn L {z | 0 ≤ z.re} := by
  intro z hz
  by_cases h : z = 0
  · subst z
    exact cont_zero.continuousWithinAt
  have hs : z ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    exact or_iff_not_imp_left.mpr fun h₀ h₁ => h (Complex.ext (le_antisymm (not_lt.mp h₀) hz) h₁)
  exact (diff_slit hs).continuousAt.continuousWithinAt

/-- The singular part of the potential on the real axis, normalized at zero. -/
def primitive (x : ℝ) : ℝ := -(x ^ 2 / π) * Real.log x + x ^ 2 / (2 * π)

@[simp] theorem primitive_zero : primitive 0 = 0 := by simp [primitive]

theorem primitive_deriv_zero : HasDerivAt primitive 0 0 := by
  let q (x : ℝ) := -(x * Real.log x) / π + x / (2 * π)
  have hc : Continuous q := (Real.continuous_mul_log.neg.div_const π).add
    (continuous_id.div_const _)
  have ht : Tendsto q (𝓝[≠] 0) (𝓝 0) := by
    have hq : q 0 = 0 := by simp [q]
    simpa only [hq] using (hc.tendsto 0).mono_left
      (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  change x ≠ 0 at hx
  rw [slope_def_field,primitive_zero,sub_zero,sub_zero]
  unfold q primitive
  have hp := Real.pi_ne_zero
  field_simp

theorem primitive_deriv (x : ℝ) : HasDerivAt primitive (L (x : ℂ)).re x := by
  by_cases hx : x = 0
  · subst x
    simpa only [ofReal_zero,zero,zero_re] using primitive_deriv_zero
  have hp := Real.pi_ne_zero
  have h := (((hasDerivAt_pow 2 x).div_const π).neg.mul (Real.hasDerivAt_log hx)).fun_add
    ((hasDerivAt_pow 2 x).div_const (2 * π))
  apply h.congr_deriv
  rw [L, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, mul_re, ofReal_re, ofReal_im,
    zero_mul, sub_zero, log_ofReal_re]
  norm_num
  field_simp
  ring

theorem primitive_cont : Continuous primitive :=
  continuous_iff_continuousAt.mpr fun x => (primitive_deriv x).continuousAt

/-- The tangential slope has the same logarithmic term as the normal
slope on the real axis, including the continuous value at zero. -/
theorem axis_im (y : ℝ) :
    (L ((y : ℂ) * I)).im = -(2 / π) * y * Real.log y := by
  simp only [L, mul_im, mul_re, ofReal_im, ofReal_re, I_im, I_re, zero_mul, one_mul,
    mul_one, add_zero, zero_add, sub_zero, log_re, norm_mul, norm_I, norm_real,
    Real.norm_eq_abs, Real.log_abs, mul_assoc]

theorem real_axis_im (x : ℝ) (hx : 0 ≤ x) : (L (x : ℂ)).im = 0 := by
  simp only [L, mul_im, ofReal_im, log_im, arg_ofReal_of_nonneg hx, mul_zero, zero_mul, add_zero]


/-- Complex primitive with the same normalization on the real axis. -/
def J (z : ℂ) := z * (L z + z / π) / 2

@[simp] theorem J_zero : J 0 = 0 := by simp [J]

theorem J_cont : ContinuousOn J {z | 0 ≤ z.re} :=
  (continuousOn_id.mul (cont.add (continuousOn_id.div_const (π:ℂ)))).div_const 2

theorem J_deriv_zero : HasDerivAt J 0 0 := by
  let q (z : ℂ) := (L z + z / π) / 2
  have hc : ContinuousAt q 0 := (cont_zero.add (continuousAt_id.div_const (π:ℂ))).div_const 2
  have hq : q 0 = 0 := by simp [q]
  have ht : Tendsto q (𝓝[≠] 0) (𝓝 0) := by
    simpa only [hq] using hc.tendsto.mono_left
      (show 𝓝[≠] (0:ℂ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  change z ≠ 0 at hz
  rw [slope_def_field,J_zero,sub_zero,sub_zero,J]
  unfold q
  field_simp

theorem J_deriv {z : ℂ} (hz : 0 ≤ z.re) : HasDerivAt J (L z) z := by
  by_cases h : z = 0
  · rw [h,zero]
    exact J_deriv_zero
  have hs : z ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    exact or_iff_not_imp_left.mpr fun h₀ h₁ => h (Complex.ext (le_antisymm (not_lt.mp h₀) hz) h₁)
  have hL := ((hasDerivAt_id' z).mul (Complex.hasDerivAt_log hs)).const_mul
    ((-(2 / π) : ℝ) : ℂ)
  have hJ := ((hasDerivAt_id' z).mul (hL.fun_add ((hasDerivAt_id' z).div_const (π:ℂ)))).div_const 2
  apply hJ.congr_deriv
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  norm_num [L]
  field_simp
  ring

theorem J_real_axis (x : ℝ) : (J (x : ℂ)).re = primitive x := by
  have hr : (L (x : ℂ)).re = -(2 / π) * x * Real.log x := by
    simp [L, mul_re, log_ofReal_re, mul_assoc]
  rw [J, div_ofNat_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, add_re, hr,
    div_ofReal_re, ofReal_re, primitive]
  ring

theorem J_axis (y : ℝ) : (J ((y : ℂ) * I)).re = -primitive y := by
  rw [J, div_ofNat_re, mul_re, add_im, axis_im, div_ofReal_im, primitive]
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, zero_mul,
    add_zero, sub_zero]
  ring

end K3.LogField
