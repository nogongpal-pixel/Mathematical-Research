import LadderBox.Diagonal
import LadderBox.ScoreTriangle
import LadderBox.ObsEval
import LadderBox.ScoreInversion

/-! # The denominator score and the off-diagonal convolution -/
noncomputable section
namespace LadderBox.Obs
open MeasureTheory Real Set Ratio

theorem fixedB {x : ℝ} (hx : 0 < x) :
    Integrable (fun u => weight u * (centered u.2 * ell x u)) rays := by
  letI : IsProbabilityMeasure unit := ⟨by simp [unit, Real.volume_Ioo]⟩
  obtain ⟨s, hs, hi⟩ := ((show ∀ᵐ s ∂unit, s ∈ Ioo (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioo).and
    (jointB hx).prod_right_ae).exists
  have hb : Integrable (fun u => weight u * centered u.2) rays := by
    refine ((integrableOn_exp_neg_Ioi 0).integrable.mul_prod (Ratio.score_pow_integrable 1)).congr ?_
    exact Filter.Eventually.of_forall fun _ => by unfold weight centered; ring
  have ho := (hi.mul_const s).norm.add (hb.norm.mul_const (-log s))
  refine ho.mono' (show Measurable (fun u => weight u * (centered u.2 * ell x u))
    by unfold weight centered ell; fun_prop).aestronglyMeasurable ?_
  filter_upwards [ae_pos] with u hu
  have h₁ : 0 ≤ ell x u :=
    log_nonneg (le_add_of_nonneg_right (div_pos (mul_pos hx hu.1) hu.2).le)
  have h₂ : 0 ≤ ell (x*s) u :=
    log_nonneg (le_add_of_nonneg_right (div_pos (mul_pos (mul_pos hx hs.1) hu.1) hu.2).le)
  have hz : ell x u ≤ ell (x*s) u + -log s := by
    have hp := div_pos (mul_pos hx hu.1) hu.2
    have ht := div_pos (mul_pos (mul_pos hx hs.1) hu.1) hu.2
    rw [ell, ell, ← sub_eq_add_neg, ← log_div (by positivity) hs.1.ne']
    apply log_le_log (by positivity)
    rw [le_div_iff₀ hs.1, add_mul, one_mul, div_mul_eq_mul_div, mul_right_comm x]
    exact add_le_add_right hs.2.le _
  simp only [Pi.add_apply, div_mul_cancel₀ _ hs.1.ne', norm_mul, Real.norm_of_nonneg h₁,
    Real.norm_of_nonneg h₂]
  exact (mul_le_mul_of_nonneg_left hz (mul_nonneg (norm_nonneg (weight u))
    (norm_nonneg (centered u.2)))).trans_eq' (by ring) |>.trans_eq (by ring)


private def inc (a t : ℝ) := ∫ v, ∫ u, exp (-u) * exp (-v) *
  log (1+t*u/(a+v)) ∂ray ∂ray

private theorem inc_meas : Measurable (Function.uncurry inc) := by
  have hm : Measurable (fun z : ((ℝ × ℝ) × ℝ) × ℝ =>
    exp (-z.2) * exp (-z.1.2) * log (1+z.1.1.2*z.2/(z.1.1.1+z.1.2))) := by fun_prop
  exact ((hm.stronglyMeasurable.integral_prod_right' (ν := ray)).integral_prod_right'
    (ν := ray)).measurable

private theorem inc_bounds {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    0 ≤ inc a t ∧ inc a t ≤ Scalar.f t := by
  let f (p : ℝ × ℝ) := exp (-p.2) * exp (-p.1) * log (1+t*p.2/(a+p.1))
  let g := Function.uncurry (Ratio.joint fun r => log (1+t*r))
  have he : ∀ᵐ p ∂rays, 0 ≤ f p ∧ f p ≤ g p := by
    refine ae_pos.mono fun p hp => ?_
    have hv := hp.1
    have hu := hp.2
    simp only [f, g, Function.uncurry, Ratio.joint, sub_eq_add_neg, exp_add]
    refine ⟨mul_nonneg (by positivity) (log_nonneg (le_add_of_nonneg_right (by positivity))),
      mul_le_mul_of_nonneg_left (log_le_log (by positivity)
        (add_le_add_left ?_ _)) (by positivity)⟩
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) hv (le_add_of_nonneg_left ha.le)
  have hi : Integrable f rays :=
    (log_integrable ht).mono' (show Measurable f by unfold f; fun_prop).aestronglyMeasurable
      (he.mono fun _ h => (Real.norm_of_nonneg h.1).trans_le h.2)
  have hc : inc a t = ∫ p, f p ∂rays := (integral_prod f hi).symm
  have hg : Scalar.f t = ∫ p, g p ∂rays :=
    (Ratio.log_expectation ht).symm.trans (integral_prod g (log_integrable ht)).symm
  rw [hc, hg]
  exact ⟨integral_nonneg_of_ae (he.mono fun _ h => h.1),
    integral_mono_ae hi (log_integrable ht) (he.mono fun _ h => h.2)⟩

private theorem base_int : Integrable (fun t => Scalar.f t / t) unit :=
  (Scalar.integrable_I zero_lt_one).1.mono_set Ioo_subset_Ioc_self

private theorem score_log_int : Integrable (fun v => exp (-v) * (centered v * log v)) ray := by
  refine ((score_pow_integrable 2).sub
    ((score_pow_integrable 1).mul_const eulerMascheroniConstant)).congr
    (Filter.Eventually.of_forall fun z => ?_)
  simp only [centered, Pi.sub_apply]
  ring

private theorem at_fixed {x w : ℝ} (hx : 0 < x) (hw : 0 < w)
    (hi : Integrable (fun v => weight (w,v) * (centered v * ell x (w,v))) ray) :
    (∫ v, weight (w,v) * (centered v * ell x (w,v)) ∂ray) =
      exp (-w) * ((∫ t, inc (x*w) t / t ∂unit) - Scalar.I 1) := by
  have hz : Integrable (fun v => exp (-w) * (exp (-v) * (centered v * log v))) ray :=
    score_log_int.const_mul _
  have e : (∫ v, exp (-v) * (centered v * log v) ∂ray) = Scalar.I 1 := by
    rw [log_score, Scalar.I, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    simp only [← exp_add, ← sub_eq_add_neg, mul_div_assoc, log_expectation ht.1]
  have h := integral_add hi hz
  have hc : (∫ v, weight (w,v) * (centered v * ell x (w,v)) ∂ray) +
      exp (-w) * Scalar.I 1 =
      exp (-w) * (∫ v, exp (-v) * (centered v * log (x*w+1*v)) ∂ray) := by
    rw [← e, ← integral_const_mul, ← integral_const_mul, ← h]
    refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun v hv => ?_)
    have hv' : 0 < v := hv
    simp only [weight, ell, one_mul]
    rw [show 1+x*w/v=(x*w+v)/v by field_simp; ring, log_div (by positivity) hv'.ne']
    ring
  rw [affine_score (mul_pos hx hw) zero_lt_one] at hc
  simp only [one_mul] at hc
  rw [mul_sub]
  exact eq_sub_of_add_eq hc

private theorem inc_mean {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    (∫ w, exp (-w) * inc (x*w) t ∂ray) = obsJ x t := by
  have hi := (tripleJ hx ht).integral_prod_left
  rw [obsJ, rays, integral_prod _ hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  dsimp only
  rw [inc, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [weight, add_comm (x*w) v]
  ring

private def partialInc (x w t : ℝ) := exp (-w) * (inc (x*w) t / t)

private theorem partial_int {x : ℝ} (hx : 0 < x) :
    Integrable (Function.uncurry (partialInc x)) (ray.prod unit) := by
  have hm : Measurable (fun p : ℝ × ℝ => inc (x*p.1) p.2) :=
    inc_meas.comp (show Measurable (fun p : ℝ × ℝ => (x*p.1,p.2)) by fun_prop)
  refine ((integrableOn_exp_neg_Ioi 0).integrable.mul_prod base_int).mono'
    (show Measurable (Function.uncurry (partialInc x)) by
      unfold Function.uncurry partialInc
      exact (by fun_prop : Measurable (fun p : ℝ × ℝ => exp (-p.1))).mul
        (hm.div measurable_snd)).aestronglyMeasurable ?_
  have he : ∀ᵐ p ∂ray.prod unit, 0 < p.1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
      (ae_restrict_mem measurableSet_Ioi)).and
    (Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
      (ae_restrict_mem measurableSet_Ioo))
  refine he.mono fun p hp => ?_
  have hh := inc_bounds (mul_pos hx hp.1) hp.2.1
  change ‖exp (-p.1) * (inc (x*p.1) p.2 / p.2)‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (div_nonneg hh.1 hp.2.1.le))]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh.2 hp.2.1.le) (exp_pos _).le

theorem obsB_increment {x : ℝ} (hx : 0 < x) :
    obsB x = ∫ t, (obsJ x t - Scalar.f t)/t ∂unit := by
  have hj := partial_int hx
  have hm : (fun t => ∫ w, partialInc x w t ∂ray) =ᵐ[unit] (fun t => obsJ x t / t) := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_
    simp only [partialInc, ← mul_div_assoc, integral_div, inc_mean hx ht.1]
  have hi : Integrable (fun t => obsJ x t / t) unit :=
    hj.integral_prod_right.congr hm
  have ho : (∫ t, Scalar.f t / t ∂unit) = Scalar.I 1 := by
    rw [Scalar.I, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hg : Integrable (fun w => exp (-w) * Scalar.I 1) ray :=
    (integrableOn_exp_neg_Ioi 0).integrable.mul_const _
  have hc : (∫ w, exp (-w) * Scalar.I 1 ∂ray) = Scalar.I 1 := by
    rw [integral_mul_const, ray, integral_exp_neg_Ioi_zero, one_mul]
  simp only [sub_div]
  rw [integral_sub hi base_int, ho, ← integral_congr_ae hm,
    ← integral_integral_swap hj, ← hc]
  erw [
    ← integral_sub hj.integral_prod_left hg, obsB, rays, integral_prod _ (fixedB hx)]
  refine integral_congr_ae (((ae_restrict_mem measurableSet_Ioi).and
    (fixedB hx).prod_right_ae).mono fun w hw => ?_)
  exact (at_fixed hx hw.1 hw.2).trans (by simp only [Function.uncurry, partialInc, integral_const_mul, mul_sub])

theorem B_eq_J {x : ℝ} (hx : 0 < x) :
    B x = J x 1 - Scalar.T 1 + J 1 x - Scalar.T x :=
  B_from_J hx (fun _ h => obsB_increment h)

theorem off_diagonal_sum {x : ℝ} (hx : 0 < x) :
    J x x + J x⁻¹ 1 + J 1 x⁻¹ =
      Sector.zetaNat 2 * log x + Sector.zetaNat 3 + Scalar.T x⁻¹ := by
  have h := A_B_inversion hx
  rw [A_eq_J hx, B_eq_J (inv_pos.mpr hx), Scalar.T_one_zeta] at h
  linarith

theorem J_one : J 1 1 = Sector.zetaNat 3 := by
  have h := off_diagonal_sum zero_lt_one
  rw [inv_one, log_one, Scalar.T_one_zeta] at h
  linarith

theorem A_one : A 1 = Sector.zetaNat 3 := (A_eq_J zero_lt_one).trans J_one

theorem B_one : B 1 = -2 * Sector.zetaNat 3 := by
  rw [B_eq_J zero_lt_one, J_one, Scalar.T_one_zeta]
  ring

theorem K_one : K 1 = 2 * Sector.zetaNat 3 := by
  rw [K_eq zero_lt_one, log_one, Scalar.T_one_zeta, B_one]
  ring

end LadderBox.Obs
end
