module

public import MirrorPeriods.SunsetExtra.ReflectionDensity
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Analytic removal of the cap density in the Stieltjes integral
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter Set Metric
open scoped Topology Real

def reflectionRemainder (a p : ℝ) (H : ℂ → ℂ) (w : ℂ) : ℂ :=
  ∫ u in Ioo (0:ℝ) a, ((u^p:ℝ):ℂ) * dslope H (-w) u

def reflectionKernel (a p : ℝ) (w : ℂ) : ℂ :=
  ∫ u in Ioo (0:ℝ) a, ((u^p:ℝ):ℂ) / ((u:ℂ)+w)

variable {a p w : ℝ} {H : ℂ → ℂ} {x y : ℂ}

theorem reflection_dslope_comm (H : ℂ → ℂ) (x y : ℂ) :
    dslope H x y = dslope H y x := by
  by_cases h : x = y
  · rw [h]
  rw [dslope_of_ne H (Ne.symm h),dslope_of_ne H h,slope_comm]

theorem reflection_dslope_bound (hH : AnalyticOnNhd ℂ H (closedBall 0 a)) :
    ∃ C : ℝ, ∀ x ∈ ball (0:ℂ) a, ∀ y ∈ ball (0:ℂ) a, ‖dslope H x y‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) a).exists_bound_of_continuousOn
    (f := deriv H) (fun z hz => (hH z hz).deriv.continuousAt.continuousWithinAt)
  refine ⟨C,?_⟩
  intro x hx y hy
  by_cases h : y = x
  · rw [h,dslope_same]
    exact hC x (ball_subset_closedBall hx)
  rw [dslope_of_ne H h,slope_def_field,norm_div,div_le_iff₀ (norm_sub_pos_iff.mpr h)]
  exact Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hH z hz).differentiableAt) hC (convex_closedBall _ _)
      (ball_subset_closedBall hx) (ball_subset_closedBall hy)

theorem reflection_dslope_analytic (hH : AnalyticOnNhd ℂ H (closedBall 0 a))
    (hx : x ∈ ball (0:ℂ) a) (hy : y ∈ ball (0:ℂ) a) :
    AnalyticAt ℂ (dslope H x) y := by
  have hd := (Complex.differentiableOn_dslope (f := H) (isOpen_ball.mem_nhds hx)).mpr
    (hH.differentiableOn.mono ball_subset_closedBall)
  exact hd.analyticAt (isOpen_ball.mem_nhds hy)

theorem reflection_ball_neg (hx : x ∈ ball (0:ℂ) a) : -x ∈ ball (0:ℂ) a := by
  simpa only [mem_ball,dist_zero_right,norm_neg] using hx

theorem reflection_ball_real {u : ℝ} (hu : u ∈ Ioo (0:ℝ) a) :
    (u:ℂ) ∈ ball (0:ℂ) a := by
  rw [mem_ball,dist_zero_right,Complex.norm_of_nonneg hu.1.le]; exact hu.2

theorem reflection_dslope_measurable (hH : AnalyticOnNhd ℂ H (closedBall 0 a))
    (hx : x ∈ ball (0:ℂ) a) (p : ℝ) :
    AEStronglyMeasurable (fun u : ℝ => ((u^p:ℝ):ℂ) * dslope H (-x) u)
      (volume.restrict (Ioo (0:ℝ) a)) := by
  apply AEStronglyMeasurable.mul (Measurable.aestronglyMeasurable (by fun_prop))
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioo
  intro u hu
  exact ((reflection_dslope_analytic hH (reflection_ball_neg hx)
    (reflection_ball_real hu)).continuousAt.comp
      (Complex.continuous_ofReal.continuousAt (x := u))).continuousWithinAt

theorem reflection_dslope_dominated (ha : 0 < a) (hp : -1 < p)
    (hH : AnalyticOnNhd ℂ H (closedBall 0 a)) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Ioo (0:ℝ) a) ∧
      ∀ᵐ u ∂volume.restrict (Ioo (0:ℝ) a), ∀ z ∈ ball (0:ℂ) a,
        ‖((u^p:ℝ):ℂ) * dslope H (-z) u‖ ≤ g u := by
  obtain ⟨C,hC⟩ := reflection_dslope_bound hH
  refine ⟨_,((intervalIntegral.integrableOn_Ioo_rpow_iff ha).mpr hp).mul_const C,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu z hz
  rw [norm_mul,Complex.norm_of_nonneg (Real.rpow_nonneg hu.1.le p)]
  exact mul_le_mul_of_nonneg_left (hC _ (reflection_ball_neg hz) _ (reflection_ball_real hu))
    (Real.rpow_nonneg hu.1.le p)

theorem reflectionRemainder_analytic (ha : 0 < a) (hp : -1 < p)
    (hH : AnalyticOnNhd ℂ H (closedBall 0 a)) :
    AnalyticAt ℂ (reflectionRemainder a p H) 0 := by
  obtain ⟨g,hg,hb⟩ := reflection_dslope_dominated ha hp hH
  refine analytic_param_integral (F := fun w u => ((u^p:ℝ):ℂ) * dslope H (-w) u)
    (ball_mem_nhds _ ha) (fun z hz => reflection_dslope_measurable hH hz p) ?_ hg hb
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu z hz
  apply AnalyticAt.fun_mul analyticAt_const
  simp_rw [reflection_dslope_comm _ _ (u:ℂ)]
  exact (reflection_dslope_analytic hH (reflection_ball_real hu)
    (reflection_ball_neg hz)).comp (f := fun t => -t) analyticAt_id.neg

theorem reflectionKernel_integrable (ha : 0 < a) (hp : -1 < p) (hw : 0 < w) :
    IntegrableOn (fun u : ℝ => ((u^p:ℝ):ℂ) / ((u:ℂ)+w)) (Ioo (0:ℝ) a) := by
  apply (((intervalIntegral.integrableOn_Ioo_rpow_iff ha).mpr hp).mul_const w⁻¹).mono'
    (Measurable.aestronglyMeasurable (by fun_prop))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [norm_div,Complex.norm_of_nonneg (Real.rpow_nonneg hu.1.le p),← Complex.ofReal_add,
    Complex.norm_of_nonneg (add_pos hu.1 hw).le,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hw (le_add_of_nonneg_left hu.1.le))
    (Real.rpow_nonneg hu.1.le p)

theorem reflection_dslope_split {u : ℝ} (hu : 0 < u) (hw : 0 < w)
    (H : ℂ → ℂ) (p : ℝ) :
    ((u^p:ℝ):ℂ) * H u / ((u:ℂ)+w) =
      ((u^p:ℝ):ℂ) * dslope H (-(w:ℂ)) u +
      H (-(w:ℂ)) * (((u^p:ℝ):ℂ) / ((u:ℂ)+w)) := by
  have h : (u:ℂ) + (w:ℂ) ≠ 0 := by
    rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr (add_pos hu hw).ne'
  have hh := sub_smul_dslope H (-(w:ℂ)) (u:ℂ)
  rw [smul_eq_mul,sub_neg_eq_add] at hh
  field_simp
  linear_combination -((u^p:ℝ):ℂ) * hh

theorem reflectionLow_split (ha : 0 < a) (hp : -1 < p) (hw : w ∈ Ioo (0:ℝ) a)
    (hH : AnalyticOnNhd ℂ H (closedBall 0 a)) :
    reflectionLow a p H w = reflectionRemainder a p H w +
      H (-(w:ℂ)) * reflectionKernel a p w := by
  obtain ⟨g,hg,hb⟩ := reflection_dslope_dominated ha hp hH
  have hi := hg.mono' (reflection_dslope_measurable hH (reflection_ball_real hw) p)
    (hb.mono fun _ h => h _ (reflection_ball_real hw))
  have hj := (reflectionKernel_integrable ha hp hw.1).const_mul (H (-(w:ℂ)))
  rw [reflectionLow,reflectionRemainder,reflectionKernel,← integral_const_mul,← integral_add hi hj]
  exact setIntegral_congr_fun measurableSet_Ioo
    (fun _ hu => reflection_dslope_split hu.1 hw.1 H p)

end MirrorPeriods.Sunset
