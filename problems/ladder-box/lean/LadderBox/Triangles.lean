import LadderBox.Observables

/-! # Two triangular substitutions for logarithmic integration on the square -/

noncomputable section
namespace LadderBox.Obs
open MeasureTheory Real Set Function

private def lower (G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  if p.2 < p.1 then G p else 0

private def scaled (G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  p.1 * G (p.1, p.1 * p.2)

private theorem slice (G : ℝ × ℝ → ℝ) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    (Integrable (fun t => lower G (s,t)) unit ↔
      Integrable (fun t => scaled G (s,t)) unit) ∧
    (∫ t, lower G (s,t) ∂unit) = ∫ t, scaled G (s,t) ∂unit := by
  have he : (fun t => lower G (s,t)) =
      (Iio s).indicator (fun t => G (s,t)) := by
    funext t
    simp [lower, Set.indicator]
  have inter : Iio s ∩ Ioo 0 1 = Ioo 0 s := by
    ext t
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hs.2⟩⟩
  have img : (fun t => s*t) '' Ioo (0:ℝ) 1 = Ioo 0 s := by
    refine Subset.antisymm (image_subset_iff.mpr (fun t ht =>
      ⟨mul_pos hs.1 ht.1, mul_lt_of_lt_one_right hs.1 ht.2⟩)) ?_
    exact fun t ht => ⟨t/s, ⟨div_pos ht.1 hs.1, (div_lt_one hs.1).mpr ht.2⟩,
      mul_div_cancel₀ _ hs.1.ne'⟩
  have hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivWithinAt (fun v => s*v) s (Ioo 0 1) t :=
    fun t _ => by simpa using ((hasDerivAt_id' t).const_mul s).hasDerivWithinAt (s := Ioo 0 1)
  have hi : InjOn (fun t => s*t) (Ioo (0:ℝ) 1) :=
    fun _ _ _ _ h => mul_left_cancel₀ hs.1.ne' h
  rw [he, integrable_indicator_iff measurableSet_Iio, integral_indicator measurableSet_Iio,
    IntegrableOn, unit, Measure.restrict_restrict measurableSet_Iio, inter, ← img]
  simpa only [img, abs_of_pos hs.1, smul_eq_mul, IntegrableOn, scaled] using
    And.intro
      (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hi (fun t => G (s,t)))
      (integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hi (fun t => G (s,t)))

private theorem slice_norm (G : ℝ × ℝ → ℝ) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    (∫ t, ‖lower G (s,t)‖ ∂unit) = ∫ t, ‖scaled G (s,t)‖ ∂unit := by
  simpa only [lower, scaled, norm_mul, norm_of_nonneg hs.1.le, apply_ite norm, norm_zero]
    using (slice (fun p => ‖G p‖) hs).2

private theorem lower_subst {G : ℝ × ℝ → ℝ} (hm : Measurable G)
    (h : Integrable (scaled G) (unit.prod unit)) :
    Integrable (lower G) (unit.prod unit) ∧
    (∫ p, lower G p ∂unit.prod unit) = ∫ p, scaled G p ∂unit.prod unit := by
  have hm' : Measurable (lower G) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst) hm measurable_const
  have hl : Integrable (lower G) (unit.prod unit) := by
    rw [integrable_prod_iff hm'.aestronglyMeasurable]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioo, h.prod_right_ae] with s hs hi
      exact (slice G hs).1.mpr hi
    · exact h.integral_norm_prod_left.congr
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => (slice_norm G hs).symm)
  refine ⟨hl, ?_⟩
  rw [integral_prod _ hl, integral_prod _ h]
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => (slice G hs).2)

private theorem diagonal_null : ∀ᵐ p ∂unit.prod unit, p.1 ≠ p.2 := by
  refine (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr ?_
  exact ae_of_all _ fun s => ae_restrict_of_ae (show ∀ᵐ t : ℝ ∂volume, s ≠ t by simp [ae_iff])



private theorem split_square {G : ℝ × ℝ → ℝ} (hm : Measurable G)
    (h : Integrable (scaled G) (unit.prod unit))
    (h' : Integrable (scaled (G ∘ Prod.swap)) (unit.prod unit)) :
    Integrable G (unit.prod unit) ∧
    (∫ p, G p ∂unit.prod unit) = (∫ p, scaled G p ∂unit.prod unit) +
      ∫ p, scaled (G ∘ Prod.swap) p ∂unit.prod unit := by
  obtain ⟨hl, hel⟩ := lower_subst hm h
  obtain ⟨hu, heu⟩ := lower_subst (hm.comp measurable_swap) h'
  have he : G =ᵐ[unit.prod unit] fun p =>
      lower G p + (lower (G ∘ Prod.swap) ∘ Prod.swap) p := by
    filter_upwards [diagonal_null] with p hp
    rcases hp.lt_or_gt with h | h <;> simp [lower, h, h.not_gt]
  refine ⟨(hl.add hu.swap).congr he.symm, (integral_congr_ae he).trans ?_⟩
  rw [integral_add hl hu.swap, hel, ← heu]
  exact congrArg (_ + ·) (integral_prod_swap (lower (G ∘ Prod.swap)))

/-- Split the unit square at t = s. Both substitutions preserve the logarithmic
measure ds dt / (s t), including the contribution of the Jacobian. -/
theorem square_triangles {F : ℝ → ℝ → ℝ} (hm : Measurable (uncurry F))
    (h1 : Integrable (fun p => F p.1 (p.1*p.2) / (p.1*p.2)) (unit.prod unit))
    (h2 : Integrable (fun p => F (p.1*p.2) p.1 / (p.1*p.2)) (unit.prod unit)) :
    Integrable (fun p => F p.1 p.2 / (p.1*p.2)) (unit.prod unit) ∧
    (∫ s, ∫ t, F s t / (s*t) ∂unit ∂unit) =
      (∫ s, ∫ t, F s (s*t) / (s*t) ∂unit ∂unit) +
      (∫ s, ∫ t, F (s*t) s / (s*t) ∂unit ∂unit) := by
  let G : ℝ × ℝ → ℝ := fun p => F p.1 p.2 / (p.1*p.2)
  have hm' : Measurable G := hm.div (measurable_fst.mul measurable_snd)
  have e1 : scaled G = fun p => F p.1 (p.1*p.2) / (p.1*p.2) := by
    funext p
    simp only [scaled, G]
    by_cases hz : p.1 = 0
    · simp [hz]
    rw [← mul_div_assoc, mul_div_mul_left _ _ hz]
  have e2 : scaled (G ∘ Prod.swap) = fun p => F (p.1*p.2) p.1 / (p.1*p.2) := by
    funext p
    simp only [scaled, G, comp_apply, Prod.fst_swap, Prod.snd_swap]
    by_cases hz : p.1 = 0
    · simp [hz]
    rw [mul_comm (p.1*p.2) p.1, ← mul_div_assoc, mul_div_mul_left _ _ hz]
  obtain ⟨hi, he⟩ := split_square hm' (by rwa [e1]) (by rwa [e2])
  rw [e1, e2, integral_prod _ hi, integral_prod _ h1, integral_prod _ h2] at he
  exact ⟨hi, he⟩

end LadderBox.Obs
end
