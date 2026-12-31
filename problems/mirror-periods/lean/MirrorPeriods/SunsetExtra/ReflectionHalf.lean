module

public import MirrorPeriods.SunsetExtra.ReflectionSlope

/-!
# The inverse square-root Stieltjes kernel and analytic tail
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter Set Metric
open scoped Topology Real

def reflectionHalfTail (a : ℝ) (z : ℂ) : ℂ :=
  ∫ u in Ioi a, ((u^(-(1/2):ℝ):ℝ):ℂ) / ((u:ℂ)+z)

variable {a w t u : ℝ}

theorem reflection_square_image (hw : 0 < w) :
    (fun t => w*t^2) '' Ioi (0:ℝ) = Ioi (0:ℝ) := by
  ext u
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact mul_pos hw (pow_pos (show 0 < t from ht) 2)
  intro hu
  have hp := div_pos (show 0 < u from hu) hw
  exact ⟨√(u/w),Real.sqrt_pos.mpr hp,by simp only [Real.sq_sqrt hp.le,mul_div_cancel₀ _ hw.ne']⟩

theorem reflection_square_inj (hw : 0 < w) :
    InjOn (fun t => w*t^2) (Ioi (0:ℝ)) := by
  intro t ht s hs he
  have h := congrArg Real.sqrt (mul_left_cancel₀ hw.ne' he)
  simpa only [Real.sqrt_sq (show 0 < t from ht).le,Real.sqrt_sq (show 0 < s from hs).le] using h

theorem reflection_square_deriv (w t : ℝ) :
    HasDerivAt (fun s => w*s^2) (w*(2*t)) t := by
  simpa using ((hasDerivAt_id' t).pow 2).const_mul w

theorem reflection_square_weight (hw : 0 < w) (ht : 0 < t) :
    |w*(2*t)| • ((w*t^2)^(-(1/2):ℝ)/(w*t^2+w)) =
      (2 * w^(-(1/2):ℝ)) * (1+t^2)⁻¹ := by
  rw [Real.rpow_neg (by positivity : 0 ≤ w*t^2),Real.rpow_neg hw.le,
    ← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,Real.sqrt_mul hw.le,Real.sqrt_sq ht.le,
    abs_of_pos (by positivity),smul_eq_mul]
  field_simp
  ring

theorem reflectionHalf_full_real (hw : 0 < w) :
    (∫ u in Ioi (0:ℝ), u^(-(1/2):ℝ)/(u+w)) = π * w^(-(1/2):ℝ) := by
  rw [← reflection_square_image hw]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t _ => (reflection_square_deriv w t).hasDerivWithinAt) (reflection_square_inj hw)]
  have h : (∫ t in Ioi (0:ℝ), |w*(2*t)| • ((w*t^2)^(-(1/2):ℝ)/(w*t^2+w))) =
      ∫ t in Ioi (0:ℝ), (2 * w^(-(1/2):ℝ)) * (1+t^2)⁻¹ :=
    setIntegral_congr_fun measurableSet_Ioi (fun _ ht => reflection_square_weight hw ht)
  rw [h,integral_const_mul,integral_Ioi_inv_one_add_sq,Real.arctan_zero]
  ring

theorem reflectionHalf_full (hw : 0 < w) :
    (∫ u in Ioi (0:ℝ), ((u^(-(1/2):ℝ):ℝ):ℂ) / ((u:ℂ)+w)) =
      (π:ℂ) * ((w^(-(1/2):ℝ):ℝ):ℂ) := by
  have h := congrArg Complex.ofReal (reflectionHalf_full_real hw)
  simpa only [← integral_complex_ofReal,Complex.ofReal_div,Complex.ofReal_add,
    Complex.ofReal_mul] using h

theorem reflectionKernel_half (ha : 0 < a) (hw : 0 < w) :
    reflectionKernel a (-(1/2)) w =
      (π:ℂ) * ((w^(-(1/2):ℝ):ℝ):ℂ) - reflectionHalfTail a w := by
  have hi : IntegrableOn (fun u : ℝ => ((u^(-(1/2):ℝ):ℝ):ℂ) / ((u:ℂ)+w)) (Ioi 0) := by
    by_contra h
    have ht := reflectionHalf_full hw
    rw [integral_undef h] at ht
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
      (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hw _).ne')) ht.symm
  rw [eq_sub_iff_add_eq,← reflectionHalf_full hw,reflectionKernel,reflectionHalfTail,
    ← integral_Ioc_eq_integral_Ioo,← Ioc_union_Ioi_eq_Ioi ha.le]
  symm
  apply setIntegral_union _ measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi ha.le))
  exact disjoint_left.mpr fun _ hx hy => not_lt.mpr hx.2 hy

theorem reflectionHalf_bound (ha : 0 < a) (hu : a < u) {v : ℂ}
    (hv : v ∈ ball (0:ℂ) (a/2)) :
    ‖((u^(-(1/2):ℝ):ℝ):ℂ) / ((u:ℂ)+v)‖ ≤ 2 * u^(-(1/2) - 1:ℝ) := by
  have hp := ha.trans hu
  have hl : u/2 ≤ ‖(u:ℂ)+v‖ := by
    have h := norm_sub_le ((u:ℂ)+v) v
    rw [add_sub_cancel_right,Complex.norm_of_nonneg hp.le] at h
    rw [mem_ball,dist_zero_right] at hv
    linarith only [h,hu,hv]
  rw [norm_div,Complex.norm_of_nonneg (Real.rpow_nonneg hp.le _),Real.rpow_sub_one hp.ne']
  apply (div_le_div_of_nonneg_left (Real.rpow_nonneg hp.le _) (half_pos hp) hl).trans
  exact le_of_eq (by ring)

theorem reflectionHalfTail_analytic (ha : 0 < a) :
    AnalyticAt ℂ (reflectionHalfTail a) 0 := by
  refine analytic_param_integral (F := fun v u => ((u^(-(1/2):ℝ):ℝ):ℂ) / ((u:ℂ)+v))
    (ball_mem_nhds _ (half_pos ha)) ?_ ?_
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-(1/2)-1:ℝ) < -1) ha).const_mul 2) ?_
  · exact fun _ _ => Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu v hv
    have h := (half_pos ha).trans (reflected_denominator hu hv)
    exact AnalyticAt.fun_div analyticAt_const (analyticAt_const.fun_add analyticAt_id)
      (norm_pos_iff.mp h)
  exact (ae_restrict_mem measurableSet_Ioi).mono fun _ hu _ hv => reflectionHalf_bound ha hu hv

theorem reflectionKernel_zero (ha : 0 < a) (hw : 0 < w) :
    reflectionKernel a 0 w = Complex.log ((a:ℂ)+w) - Complex.log (w:ℂ) := by
  have h := layerWeight_integral hw le_rfl ha.le
  rw [zero_add,Real.log_div (add_pos ha hw).ne' hw.ne'] at h
  have he := congrArg Complex.ofReal h
  rw [Complex.ofReal_sub,Complex.ofReal_log (add_pos ha hw).le,Complex.ofReal_log hw.le,
    Complex.ofReal_add,← integral_complex_ofReal] at he
  simpa [reflectionKernel,layerWeight] using he

theorem reflectionKernel_succ (ha : 0 < a) {p : ℝ} (hp : -1 < p) (hw : 0 < w) :
    reflectionKernel a (p+1) w =
      (∫ u in Ioo (0:ℝ) a, ((u^p:ℝ):ℂ)) - (w:ℂ) * reflectionKernel a p w := by
  have hi : IntegrableOn (fun u : ℝ => ((u^p:ℝ):ℂ)) (Ioo (0:ℝ) a) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff ha).mpr hp).ofReal (𝕜 := ℂ)
  have hj := (reflectionKernel_integrable ha hp hw).const_mul (w:ℂ)
  rw [reflectionKernel,reflectionKernel,← integral_const_mul,← integral_sub hi hj]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  have hh : (u:ℂ) + (w:ℂ) ≠ 0 := by
    rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr (add_pos hu.1 hw).ne'
  simp only [Real.rpow_add_one hu.1.ne',Complex.ofReal_mul]
  field_simp
  ring

end MirrorPeriods.Sunset
