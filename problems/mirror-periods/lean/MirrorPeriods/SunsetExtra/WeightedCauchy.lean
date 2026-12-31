module

public import MirrorPeriods.SunsetExtra.AffineModel
public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.Complex.Liouville

/-!
# A Cauchy estimate with a quadratic pole at one
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Real Metric
open scoped ComplexConjugate

variable {r B : ℝ} {f : ℂ → ℂ}

theorem taylorCoeff_circle (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball 0 r)) (m : ℕ) :
    taylorCoeff f m = circleAverage (fun z => f z / z^m) 0 r := by
  rw [taylorCoeff_formula,circleAverage_eq_circleIntegral hr.ne']
  have h := hf.circleIntegral_one_div_sub_center_pow_smul hr m
  have he : (fun z : ℂ => (z-0)⁻¹ • (f z / z^m)) =
      (fun z => (1/(z-0)^(m+1)) • f z) := by
    funext z
    simp only [smul_eq_mul,sub_zero,pow_succ,div_eq_mul_inv,mul_inv_rev]
    ring
  rw [he,h,smul_eq_mul,smul_eq_mul]
  have hi : (2 * (π:ℂ) * Complex.I) ≠ 0 := by simp
  field_simp

theorem poisson_at_square (hr : 0 < r) {z : ℂ} (hz : ‖z‖ = r) :
    poissonKernel 0 ((r:ℂ)^2) z = (1-r^2) / ‖1-z‖^2 := by
  have he : z - (r:ℂ)^2 = z * (1-conj z) := by
    rw [mul_sub,mul_one,Complex.mul_conj',hz]
  rw [poissonKernel_def,sub_zero,sub_zero,he,norm_mul,hz,norm_pow,
    Complex.norm_of_nonneg hr.le,← map_one (starRingEnd ℂ),← map_sub,Complex.norm_conj,map_one]
  field_simp

theorem mean_poisson (hr : 0 < r) (hr' : r < 1) :
    circleAverage (fun z : ℂ => (1-r^2) / ‖1-z‖^2) 0 r = 1 := by
  have hz : (r:ℂ)^2 ∈ ball (0:ℂ) r := by
    rw [mem_ball,dist_zero_right,norm_pow,Complex.norm_of_nonneg hr.le,pow_two]
    exact mul_lt_of_lt_one_right hr hr'
  have hf : DiffContOnCl ℂ (fun _ => (1:ℂ)) (ball (0:ℂ) r) := diffContOnCl_const
  have he := hf.circleAverage_poissonKernel_smul hz
  let P := fun z : ℂ => (1-r^2) / ‖1-z‖^2
  have hi : CircleIntegrable P 0 r := by
    apply ContinuousOn.circleIntegrable hr.le
    refine ContinuousOn.div continuousOn_const (by fun_prop) ?_
    intro z h
    have hne : (1:ℂ) ≠ z := by
      rintro rfl
      exact hr'.ne (by simpa [mem_sphere] using h.symm)
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  have hh : circleAverage (Complex.ofRealCLM ∘ P) 0 r = 1 := by
    apply Eq.trans _ he
    refine circleAverage_congr_sphere fun z hz => ?_
    have hzr : ‖z‖ = r := by simpa [mem_sphere,abs_of_pos hr] using hz
    change (P z : ℂ) = poissonKernel 0 ((r:ℂ)^2) z • (1:ℂ)
    rw [Complex.real_smul,mul_one,poisson_at_square hr hzr]
  rw [ContinuousLinearMap.circleAverage_comp_comm _ hi] at hh
  exact Complex.ofReal_injective (hh.trans Complex.ofReal_one.symm)

theorem weighted_Cauchy (hr : 0 < r) (hr' : r < 1) (hf : DiffContOnCl ℂ f (ball 0 r))
    (h : ∀ z, ‖z‖ = r → ‖f z‖ * ‖z-1‖^2 ≤ B) (m : ℕ) :
    ‖taylorCoeff f m‖ ≤ B / (1-r^2) / r^m := by
  let P := fun z : ℂ => (1-r^2) / ‖1-z‖^2
  have hp : ∀ z ∈ sphere (0:ℂ) r, (1:ℂ) ≠ z := by
    rintro _ hz rfl
    exact hr'.ne (by simpa [mem_sphere] using hz.symm)
  have hc : ContinuousOn P (sphere 0 r) :=
    ContinuousOn.div continuousOn_const (by fun_prop)
      (fun z hz => pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hp z hz))))
  have hc' : ContinuousOn f (sphere 0 r) := by
    have h₁ := hf.continuousOn
    rw [closure_ball _ hr.ne'] at h₁
    exact h₁.mono sphere_subset_closedBall
  have hi : ContinuousOn (fun z => ‖f z / z^m‖) (sphere (0:ℂ) r) := by
    apply ContinuousOn.norm
    refine ContinuousOn.div hc' (by fun_prop) (fun z hz => pow_ne_zero _ ?_)
    exact ne_of_mem_sphere hz hr.ne'
  let C := B/(1-r^2)/r^m
  rw [taylorCoeff_circle hr hf]
  apply norm_circleAverage_le_circleAverage_norm.trans
  refine le_trans (circleAverage_mono (hi.circleIntegrable hr.le)
    ((continuousOn_const (c := C) |>.smul hc).circleIntegrable hr.le) ?_) ?_
  · rw [abs_of_pos hr]
    intro z hz
    have hz' : ‖z‖ = r := by simpa [mem_sphere] using hz
    have h₁ := norm_pos_iff.mpr (sub_ne_zero.mpr (hp z hz))
    have h₂ : 0 < 1-r^2 := sub_pos.mpr (pow_lt_one₀ hr.le hr' (by decide))
    change ‖f z / z^m‖ ≤ C * P z
    rw [norm_div,norm_pow,hz']
    unfold C P
    field_simp
    simpa only [norm_sub_rev z 1] using h z hz'
  change circleAverage (fun z => C • P z) 0 r ≤ C
  rw [circleAverage_fun_smul,show circleAverage P 0 r = 1 from mean_poisson hr hr',
    smul_eq_mul,mul_one]

end MirrorPeriods.Sunset
