import LadderBox.ObsInt

/-! # Domination for the three-exponential interaction integral -/
noncomputable section
namespace LadderBox.Obs
open Real MeasureTheory Set


theorem rescale {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hf : IntervalIntegrable (fun t => f t / t) volume 0 b) :
    Integrable (fun t => f (b*t)/t) unit ∧
    (∫ t, f (b*t)/t ∂unit) = ∫ t in (0:ℝ)..b, f t/t := by
  have hi : IntervalIntegrable (fun t => f (b*t)/(b*t)) volume 0 1 := by
    simpa only [zero_div, div_self hb.ne'] using hf.comp_mul_left (c := b)
  have he : EqOn (fun t => b * (f (b*t)/(b*t))) (fun t => f (b*t)/t) (Ioo 0 1) :=
    fun t ht => by have ht' := ht.1; field_simp
  refine ⟨((hi.const_mul b).1.mono_set Ioo_subset_Ioc_self).congr_fun he measurableSet_Ioo, ?_⟩
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun u => f u/u) b
  rw [mul_zero, mul_one, smul_eq_mul, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← integral_const_mul] at h
  exact (setIntegral_congr_fun measurableSet_Ioo he).symm.trans h

theorem measurable_f : Measurable Scalar.f := by
  exact (show Measurable (fun p : ℝ × ℝ => log (1 + p.1 * p.2)/(1 + p.2)^2)
    by fun_prop).stronglyMeasurable.integral_prod_right'.measurable

theorem rescaleF {b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    Integrable (fun t => Scalar.f (b*s*t)/(s*t)) unit ∧
    (∫ t, Scalar.f (b*s*t)/(s*t) ∂unit) = Scalar.I (b*s)/s := by
  have h := rescale (mul_pos hb hs) (Scalar.integrable_I (mul_pos hb hs))
  simp only [div_mul_eq_div_div_swap]
  rw [integral_div, h.2]
  exact ⟨h.1.div_const _, rfl⟩

theorem jointF {b : ℝ} (hb : 0 < b) :
    Integrable (fun p : ℝ × ℝ => Scalar.f (b*p.1*p.2) / (p.1*p.2)) (unit.prod unit) := by
  have hm : Measurable (fun p : ℝ × ℝ => Scalar.f (b*p.1*p.2) / (p.1*p.2)) :=
    (measurable_f.comp (show Measurable (fun p : ℝ × ℝ => b*p.1*p.2) by fun_prop)).div
      (by fun_prop)
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨(ae_restrict_mem measurableSet_Ioo).mono fun _ hs => (rescaleF hb hs.1).1, ?_⟩
  refine (rescale hb (Scalar.integrable_T hb)).1.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  refine (rescaleF hb hs.1).2.symm.trans (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (norm_of_nonneg (div_nonneg (Scalar.f_nonneg (mul_pos (mul_pos hb hs.1) ht.1))
    (mul_pos hs.1 ht.1).le)).symm

theorem integralF {b : ℝ} (hb : 0 < b) :
    (∫ s, ∫ t, Scalar.f (b*s*t) / (s*t) ∂unit ∂unit) = Scalar.T b :=
  (integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun _ hs =>
    (rescaleF hb hs.1).2)).trans (rescale hb (Scalar.integrable_T hb)).2

theorem fixedA {x : ℝ} (hx : 0 < x) :
    Integrable (fun u => weight u * (centered u.1 * ell x u)) rays := by
  letI : IsProbabilityMeasure unit := ⟨by simp [unit, Real.volume_Ioo]⟩
  obtain ⟨s, hs, hi⟩ := ((show ∀ᵐ s ∂unit, s ∈ Ioo (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioo).and
    (jointA hx).prod_right_ae).exists
  have hb : Integrable (fun u => weight u * centered u.1) rays := by
    refine ((Ratio.score_pow_integrable 1).mul_prod (integrableOn_exp_neg_Ioi 0).integrable).congr ?_
    exact Filter.Eventually.of_forall fun _ => by unfold weight centered; ring
  have ho := (hi.mul_const s).norm.add (hb.norm.mul_const (-log s))
  refine ho.mono' (show Measurable (fun u => weight u * (centered u.1 * ell x u))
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
    (norm_nonneg (centered u.1)))).trans_eq' (by ring) |>.trans_eq (by ring)

abbrev triples := rays.prod Ratio.ray

def termJ (a b : ℝ) (p : (ℝ × ℝ) × ℝ) :=
  weight p.1 * exp (-p.2) * log (1 + b*p.2/(p.1.2 + a*p.1.1))

theorem triple_pos :
    ∀ᵐ p ∂triples, (0 < p.1.1 ∧ 0 < p.1.2) ∧ 0 < p.2 :=
  (Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually ae_pos).and
    (Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually (ae_restrict_mem measurableSet_Ioi))

theorem triple_bounds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    ∀ᵐ p ∂triples, 0 ≤ termJ a b p ∧ termJ a b p ≤ termJ 0 b p := by
  filter_upwards [triple_pos] with p hp
  have hm : 0 ≤ weight p.1 * exp (-p.2) := by unfold weight; positivity
  have h₀ := mul_nonneg ha hp.1.1.le
  have h₁ := div_pos (mul_pos hb hp.2) (add_pos_of_pos_of_nonneg hp.1.2 h₀)
  refine ⟨mul_nonneg hm (log_nonneg (le_add_of_nonneg_right h₁.le)), ?_⟩
  unfold termJ
  rw [zero_mul, add_zero]
  exact mul_le_mul_of_nonneg_left
    (log_le_log (by positivity) (add_le_add_left (div_le_div_of_nonneg_left
      (mul_pos hb hp.2).le hp.1.2 (le_add_of_nonneg_right h₀)) _)) hm

theorem triple_zero {b : ℝ} (hb : 0 < b) :
    Integrable (termJ 0 b) triples ∧
    (∫ p, termJ 0 b p ∂triples) = Scalar.f b := by
  let f := fun p : ℝ × ℝ × ℝ => exp (-p.1) *
    Ratio.joint (fun r => log (1 + b*r)) p.2.1 p.2.2
  have he : termJ 0 b = f ∘ MeasurableEquiv.prodAssoc := by
    funext p
    change termJ 0 b p = f (p.1.1, p.1.2, p.2)
    simp only [termJ, f, weight, Ratio.joint, sub_eq_add_neg, exp_add, zero_mul,
      add_zero, mul_div_assoc]
    ring
  have hm := measurePreserving_prodAssoc Ratio.ray Ratio.ray Ratio.ray
  rw [he]
  refine ⟨hm.integrable_comp_of_integrable
    ((integrableOn_exp_neg_Ioi 0).integrable.mul_prod (Ratio.log_integrable hb)), ?_⟩
  refine (hm.integral_comp' f).trans ?_
  refine (integral_prod_mul (fun x : ℝ => exp (-x))
    (Function.uncurry (Ratio.joint (fun r => log (1 + b*r))))).trans ?_
  rw [integral_prod _ (Ratio.log_integrable hb)]
  simp only [Ratio.ray, integral_exp_neg_Ioi_zero, one_mul]
  exact Ratio.log_expectation hb


theorem tripleJ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun p : (ℝ × ℝ) × ℝ => weight p.1 * exp (-p.2) *
      log (1 + b * p.2 / (p.1.2 + a*p.1.1))) (rays.prod Ratio.ray) := by
  change Integrable (termJ a b) triples
  refine (triple_zero hb).1.mono' (by unfold termJ weight; fun_prop) ?_
  exact (triple_bounds ha.le hb).mono fun _ h => (norm_of_nonneg h.1).trans_le h.2

theorem obsJ_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    obsJ a b = ∫ p, termJ a b p ∂triples :=
  (integral_prod (termJ a b) (tripleJ ha hb)).symm

theorem obsJ_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ obsJ a b ∧ obsJ a b ≤ Scalar.f b := by
  rw [obsJ_eq ha hb, ← (triple_zero hb).2]
  exact ⟨integral_nonneg_of_ae ((triple_bounds ha.le hb).mono fun _ h => h.1),
    integral_mono_ae (tripleJ ha hb) (triple_zero hb).1
      ((triple_bounds ha.le hb).mono fun _ h => h.2)⟩

theorem jointJ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun p : ℝ × ℝ => obsJ (a*p.1) (b*p.1*p.2) / (p.1*p.2)) (unit.prod unit) := by
  have hm : Measurable (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ =>
      termJ (a*p.1.1.1) (b*p.1.1.1*p.1.1.2) (p.1.2,p.2)) := by
    unfold termJ weight
    fun_prop
  have hj : Measurable (fun p : ℝ × ℝ => obsJ (a*p.1) (b*p.1*p.2)) :=
    ((hm.stronglyMeasurable.integral_prod_right' (ν := Ratio.ray)).integral_prod_right'
      (ν := rays)).measurable
  refine (jointF hb).mono' (hj.div (by fun_prop)).aestronglyMeasurable ?_
  have hu : ∀ᵐ p ∂unit.prod unit, p.1 ∈ Ioo (0:ℝ) 1 ∧ p.2 ∈ Ioo (0:ℝ) 1 :=
    (Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (ae_restrict_mem measurableSet_Ioo)).and
      (Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually (ae_restrict_mem measurableSet_Ioo))
  filter_upwards [hu] with p hp
  have h := obsJ_bounds (mul_pos ha hp.1.1) (mul_pos (mul_pos hb hp.1.1) hp.2.1)
  have he := (mul_pos hp.1.1 hp.2.1).le
  rw [Real.norm_of_nonneg (div_nonneg h.1 he)]
  exact div_le_div_of_nonneg_right h.2 he

theorem integrableJ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun p : ℝ × (ℝ × ℝ) × ℝ => weight p.2.1 * exp (-p.2.2) *
      log (1 + b*p.1 * p.2.2 / (p.2.1.2 + a*p.2.1.1)) / p.1)
        (unit.prod (rays.prod Ratio.ray)) := by
  have hm : Measurable (fun p : ℝ × (ℝ × ℝ) × ℝ => termJ a (b*p.1) p.2 / p.1) := by
    unfold termJ weight
    fun_prop
  change Integrable (fun p : ℝ × (ℝ × ℝ) × ℝ => termJ a (b*p.1) p.2 / p.1) (unit.prod triples)
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨(ae_restrict_mem measurableSet_Ioo).mono fun s hs =>
    (tripleJ ha (mul_pos hb hs.1)).div_const s, ?_⟩
  refine (rescale hb (Scalar.integrable_I hb)).1.mono'
    hm.aestronglyMeasurable.norm.integral_prod_right' ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have h := mul_pos hb hs.1
  change ‖∫ p, ‖termJ a (b*s) p / s‖ ∂triples‖ ≤ Scalar.f (b*s) / s
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have he : (∫ p, ‖termJ a (b*s) p / s‖ ∂triples) = obsJ a (b*s) / s := by
    rw [obsJ_eq ha h, ← integral_div]
    exact integral_congr_ae ((triple_bounds ha.le h).mono fun _ ht =>
      norm_of_nonneg (div_nonneg ht.1 hs.1.le))
  exact he.trans_le (div_le_div_of_nonneg_right (obsJ_bounds ha h).2 hs.1.le)

end LadderBox.Obs
end
