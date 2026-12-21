import LadderBox.Scalar
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod

open Real MeasureTheory Filter Set Function
open scoped Topology
noncomputable section
namespace LadderBox.Ratio

/-- Lebesgue measure on the positive half-line. -/
abbrev ray : Measure ℝ := volume.restrict (Ioi 0)

/-- The second variable is the numerator; both inputs have unit exponential density. -/
def joint (g : ℝ → ℝ) (v u : ℝ) := exp (-u - v) * g (u / v)

private def changed (g : ℝ → ℝ) (v r : ℝ) := v * exp (-((1 + r) * v)) * g r

private theorem moment {r : ℝ} (hr : 0 < r) :
    (∫ v, v * exp (-((1 + r) * v)) ∂ray) = 1 / (1 + r) ^ 2 := by
  simpa [show (2 : ℝ) - 1 = 1 by norm_num, rpow_two, div_pow, ray] using
    integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 1 + r) (by norm_num) (by positivity)

private theorem norm_changed (g : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ v, ‖changed g v r‖ ∂ray) = ‖g r / (1 + r) ^ 2‖ := by
  have h : ∀ᵐ v ∂ray, ‖changed g v r‖ = v * exp (-((1 + r) * v)) * ‖g r‖ :=
    (ae_restrict_mem measurableSet_Ioi).mono fun v hv => by
      rw [changed, norm_mul, Real.norm_of_nonneg (mul_nonneg (le_of_lt hv) (exp_pos _).le)]
  rw [integral_congr_ae h, integral_mul_const, moment hr, norm_div,
      Real.norm_of_nonneg (sq_nonneg _), div_mul_eq_mul_div, one_mul]

private theorem changed_iff {g : ℝ → ℝ} (hg : Measurable g) :
    Integrable (uncurry (changed g)) (ray.prod ray) ↔
      Integrable (fun r => g r / (1 + r) ^ 2) ray := by
  have hm : Measurable (uncurry (changed g)) := by unfold uncurry changed; fun_prop
  have hi : ∀ᵐ r ∂ray, Integrable (fun v => changed g v r) ray := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun r hr => ?_
    suffices Integrable (fun v => v * exp (-((1 + r) * v))) ray from this.mul_const (g r)
    exact of_not_not fun hn => (show 1 / (1 + r) ^ 2 ≠ (0 : ℝ) by
      have : 0 < r := hr
      positivity) ((moment hr).symm.trans (integral_undef hn))
  simp only [integrable_prod_iff' hm.aestronglyMeasurable, uncurry_apply_pair, and_iff_right hi]
  rw [← integrable_norm_iff (f := fun r => g r / (1 + r) ^ 2)
      (Measurable.aestronglyMeasurable (by fun_prop))]
  exact integrable_congr ((ae_restrict_mem measurableSet_Ioi).mono fun _ hr => norm_changed g hr)

private theorem subst_fun (g : ℝ → ℝ) {v : ℝ} (hv : 0 < v) (r : ℝ) :
    changed g v r = v * joint g v (r * v) := by
  rw [changed, joint, mul_div_cancel_right₀ _ hv.ne', show -((1 + r) * v) = -(r * v) - v by ring,
    mul_assoc]

private theorem ray_scale (h : ℝ → ℝ) {v : ℝ} (hv : 0 < v) :
    (∫ r, v * h (r * v) ∂ray) = ∫ u, h u ∂ray := by
  rw [ray, integral_const_mul, integral_comp_mul_right_Ioi h 0 hv, zero_mul, smul_eq_mul,
    mul_inv_cancel_left₀ hv.ne']

/-- A test function of the ratio of two independent rate-one exponentials. -/
theorem expectation {g : ℝ → ℝ} (hg : Measurable g)
    (hi : Integrable (fun r => g r / (1 + r) ^ 2) ray) :
    (∫ v, ∫ u, exp (-u - v) * g (u / v) ∂ray ∂ray) =
      ∫ r, g r / (1 + r) ^ 2 ∂ray := by
  calc
    _ = ∫ v, ∫ r, changed g v r ∂ray ∂ray := by
      refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun v hv => ?_)
      simpa only [subst_fun g hv, joint] using (ray_scale (joint g v) hv).symm
    _ = ∫ r, ∫ v, changed g v r ∂ray ∂ray :=
      integral_integral_swap ((changed_iff hg).mpr hi)
    _ = _ := by
      refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun r hr => ?_)
      simp only [changed, integral_mul_const, moment hr, div_mul_eq_mul_div, one_mul]

private theorem ray_scale_iff (h : ℝ → ℝ) {v : ℝ} (hv : 0 < v) :
    Integrable h ray ↔ Integrable (fun r => v * h (r * v)) ray := by
  have he : (fun r => r * v) '' Ioi (0 : ℝ) = Ioi 0 :=
    Subset.antisymm (Set.image_subset_iff.mpr fun _ hr => mul_pos hr hv)
      (fun u hu => ⟨u / v, div_pos hu hv, div_mul_cancel₀ _ hv.ne'⟩)
  have hd : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun u => u * v) v (Ioi 0) r :=
    fun r _ => by simpa using ((hasDerivAt_id' r).mul_const v).hasDerivWithinAt (s := Ioi 0)
  simpa only [he, abs_of_pos hv, smul_eq_mul, IntegrableOn, ray] using
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd
      (fun _ _ _ _ heq => mul_right_cancel₀ hv.ne' heq) h

theorem joint_integrable_iff {g : ℝ → ℝ} (hg : Measurable g) :
    Integrable (uncurry (joint g)) (ray.prod ray) ↔
    Integrable (fun r => g r / (1 + r) ^ 2) ray := by
  have hm : Measurable (uncurry (changed g)) := by unfold uncurry changed; fun_prop
  have hj : Measurable (uncurry (joint g)) := by unfold uncurry joint; fun_prop
  rw [← changed_iff hg, integrable_prod_iff hj.aestronglyMeasurable,
    integrable_prod_iff hm.aestronglyMeasurable]
  refine and_congr
    (eventually_congr ((ae_restrict_mem measurableSet_Ioi).mono fun v hv => ?_))
    (integrable_congr ((ae_restrict_mem measurableSet_Ioi).mono fun v hv => ?_))
  · simpa only [uncurry_apply_pair, subst_fun g hv] using ray_scale_iff (joint g v) hv
  · simpa only [uncurry_apply_pair, subst_fun g hv, norm_mul, Real.norm_of_nonneg (le_of_lt hv)]
      using (ray_scale (fun u => ‖joint g v u‖) hv).symm

theorem log_integrable {t : ℝ} (ht : 0 < t) :
    Integrable (uncurry (joint (fun r => log (1 + t * r)))) (ray.prod ray) :=
  (joint_integrable_iff (by fun_prop)).mpr (Scalar.integrable_ratio ht)

theorem log_expectation {t : ℝ} (ht : 0 < t) :
    (∫ v, ∫ u, exp (-u - v) * log (1 + t * (u / v)) ∂ray ∂ray) = Scalar.f t :=
  expectation (g := fun r => log (1 + t * r)) (by fun_prop) (Scalar.integrable_ratio ht)

theorem log_expectation_eq {t : ℝ} (ht : 0 < t) :
    (∫ v, ∫ u, exp (-u - v) * log (1 + t * (u / v)) ∂ray ∂ray) =
      if t = 1 then 1 else t * log t / (t - 1) :=
  (log_expectation ht).trans (Scalar.f_eq ht)

end LadderBox.Ratio
end
