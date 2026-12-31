module

public import MirrorPeriods.SunsetExtra.ReflectionLayer
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Factorization of the cap distribution through an analytic unit
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter Set Real
open scoped Topology

def reflectionUnit (u : ℂ) : ℂ := (1 + Complex.sqrt (1-u))⁻¹

def reflectionDensity (n : ℕ) (u : ℂ) : ℂ :=
  (reflectionTailConstant n:ℂ) * reflectionUnit u ^ (alpha n:ℂ) *
    G n (-(u * reflectionUnit u))

variable {n : ℕ} {u : ℝ}

theorem reflectionUnit_zero : reflectionUnit 0 = (2:ℂ)⁻¹ := by
  norm_num [reflectionUnit]

theorem reflectionUnit_real (hu : u ≤ 1) :
    reflectionUnit (u:ℂ) = (((1 + √(1-u))⁻¹ : ℝ):ℂ) := by
  rw [reflectionUnit,Complex.ofReal_inv,Complex.ofReal_add,← reflect_sqrt_real (sub_nonneg.mpr hu)]
  push_cast; rfl

theorem reflectionUnit_analytic : AnalyticAt ℂ reflectionUnit 0 := by
  unfold reflectionUnit
  apply AnalyticAt.fun_inv
  · refine AnalyticAt.fun_add analyticAt_const (reflect_sqrt_comp ?_ ?_)
    · fun_prop
    norm_num
  norm_num

theorem reflectionUnit_slit : reflectionUnit 0 ∈ Complex.slitPlane := by
  rw [reflectionUnit_zero,Complex.mem_slitPlane_iff]
  left; norm_num [Complex.inv_re]

theorem reflectionDensity_analytic (hn : 4 ≤ n) :
    AnalyticAt ℂ (reflectionDensity n) 0 := by
  have h := reflectionUnit_analytic.cpow (analyticAt_const (v := (alpha n:ℂ))) reflectionUnit_slit
  have hg : AnalyticAt ℂ (G n) (-(0 * reflectionUnit 0)) := by
    exact G_analytic hn (by simp)
  exact (analyticAt_const.fun_mul h).fun_mul
    (hg.comp (f := fun u => -(u * reflectionUnit u)) ((analyticAt_id.fun_mul reflectionUnit_analytic).neg))

theorem reflectionDensity_zero_ne (hn : 4 ≤ n) : reflectionDensity n 0 ≠ 0 := by
  rw [reflectionDensity,zero_mul,neg_zero]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) (G_zero_ne n)
  · exact Complex.ofReal_ne_zero.mpr (reflectionTailConstant_pos (by omega : 0 < n)).ne'
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero reflectionUnit_slit))

theorem reflectionUnit_arg (hu : u ≤ 1) :
    u * (1 + √(1-u))⁻¹ = 1 - √(1-u) := by
  rw [← div_eq_mul_inv,div_eq_iff (by positivity)]
  nlinarith [sq_sqrt (sub_nonneg.mpr hu)]

theorem reflectionTail_density (hn : 4 ≤ n) (hu : 0 < u) (hu' : u < 1)
    (hc : (n:ℝ)*u ≤ 2) :
    (reflectionTail n (1-u) : ℂ) = ((u ^ alpha n : ℝ) : ℂ) * reflectionDensity n u := by
  let r := (1 + √(1-u))⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sqrt_nonneg _))
  have hd := mul_le_of_le_one_right hu.le hr'
  have hs : (1-u*r)^2 = 1-u := by
    rw [show u*r = 1-√(1-u) from reflectionUnit_arg hu'.le,sub_sub_cancel,sq_sqrt
      (sub_nonneg.mpr hu'.le)]
  have hh := reflectionTail_formula hn (mul_pos hu hr) (hd.trans_lt hu')
    ((mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n)).trans hc)
  rw [hs,← Complex.ofReal_cpow (mul_pos hu hr).le,Real.mul_rpow hu.le hr.le] at hh
  rw [hh,reflectionDensity,reflectionUnit_real hu'.le]
  change _ = ((u ^ alpha n : ℝ) : ℂ) * ((reflectionTailConstant n:ℂ) * (r:ℂ)^(alpha n:ℂ) *
    G n (-(u * (r:ℂ))))
  rw [← Complex.ofReal_cpow hr.le,Complex.ofReal_mul,Complex.ofReal_mul]
  ring

def reflectionLow (a p : ℝ) (H : ℂ → ℂ) (w : ℂ) : ℂ :=
  ∫ u in Ioo (0:ℝ) a, ((u^p:ℝ):ℂ) * H u / ((u:ℂ)+w)

theorem reflection_split (hn : 4 ≤ n) {a w : ℝ} (hw : 0 < w)
    (ha : 0 < a) (ha' : a < 1) (hc : (n:ℝ)*a ≤ 2) :
    reflectionTransform n w = reflectionLow a (alpha n) (reflectionDensity n) w +
      reflectionHigh n a w := by
  rw [reflectionTransform_split n hw ha ha',reflectionLow]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  simp only [reflectionTail_density hn hu.1 (hu.2.trans ha')
    ((mul_le_mul_of_nonneg_left hu.2.le (Nat.cast_nonneg n)).trans hc)]

end MirrorPeriods.Sunset
