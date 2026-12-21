import LadderBox.JBounds
import LadderBox.Triangles

/-! # The score at the denominator as the sum of two triangular integrals -/
noncomputable section
namespace LadderBox.Obs
open Real MeasureTheory Set Function

private def exchange : (ℝ × ℝ) × ℝ ≃ᵐ (ℝ × ℝ) × ℝ :=
  (MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodComm)).trans MeasurableEquiv.prodComm

private theorem exchange_law : MeasurePreserving exchange triples triples := by
  have h : MeasurePreserving Prod.swap rays rays := Measure.measurePreserving_swap
  have h' : MeasurePreserving Prod.swap (Ratio.ray.prod rays) triples :=
    Measure.measurePreserving_swap
  exact h'.comp (((MeasurePreserving.id Ratio.ray).prod h).comp
    (measurePreserving_prodAssoc Ratio.ray Ratio.ray Ratio.ray))

private theorem log_increment {v x : ℝ} (hv : 0 < v) (hx : 0 < x) :
    log (1 + x / v) = log (v+x) - log v := by
  rw [← log_div (add_pos hv hx).ne' hv.ne', add_div, div_self hv.ne']

private theorem term_exchange {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (p : (ℝ × ℝ) × ℝ) (hp : (0 < p.1.1 ∧ 0 < p.1.2) ∧ 0 < p.2) :
    termJ a b p - termJ 0 b p = termJ b a (exchange p) - termJ 0 a (exchange p) := by
  have hu := hp.1.2
  have hv := mul_pos ha hp.1.1
  have hw := mul_pos hb hp.2
  rw [show exchange p = ((p.2, p.1.2),p.1.1) from rfl]
  simp only [termJ, weight, zero_mul, add_zero, log_increment (add_pos hu hv) hw,
    log_increment (add_pos hu hw) hv, log_increment hu hw, log_increment hu hv,
    add_right_comm p.1.2 (a*p.1.1) (b*p.2)]
  ring

/-- Swapping the two numerator exponentials keeps the mixed logarithmic
increment fixed. -/
theorem obsJ_diff_swap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    obsJ a b - Scalar.f b = obsJ b a - Scalar.f a := by
  have h₁ : Integrable (termJ a b) triples := tripleJ ha hb
  have h₂ : Integrable (termJ b a) triples := tripleJ hb ha
  rw [obsJ_eq ha hb, obsJ_eq hb ha, ← (triple_zero hb).2, ← (triple_zero ha).2,
    ← integral_sub h₁ (triple_zero hb).1, ← integral_sub h₂ (triple_zero ha).1]
  refine Eq.trans ?_ (exchange_law.integral_comp' (fun p => termJ b a p - termJ 0 a p))
  exact integral_congr_ae (triple_pos.mono fun p hp => term_exchange ha hb p hp)

private def deltaJ (a b : ℝ) := obsJ a b - Scalar.f b

private theorem measurable_delta (x : ℝ) :
    Measurable (uncurry (fun s t => deltaJ (x*s) t)) := by
  have hm : Measurable (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ =>
      termJ (x*p.1.1.1) p.1.1.2 (p.1.2,p.2)) := by
    unfold termJ weight
    fun_prop
  have hj : Measurable (fun p : ℝ × ℝ => obsJ (x*p.1) p.2) :=
    ((hm.stronglyMeasurable.integral_prod_right' (ν := Ratio.ray)).integral_prod_right'
      (ν := rays)).measurable
  exact hj.sub (measurable_f.comp measurable_snd)

private theorem triangle_delta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun p : ℝ × ℝ => deltaJ (a*p.1) (b*p.1*p.2) / (p.1*p.2)) (unit.prod unit) ∧
    (∫ p : ℝ × ℝ, deltaJ (a*p.1) (b*p.1*p.2) / (p.1*p.2) ∂unit.prod unit) =
      J a b - Scalar.T b := by
  simp only [deltaJ, sub_div]
  refine ⟨(jointJ ha hb).sub (jointF hb), ?_⟩
  rw [integral_sub (jointJ ha hb) (jointF hb), integral_prod _ (jointJ ha hb),
    integral_prod _ (jointF hb), ← integralF hb]
  rfl

private theorem swapped_triangle {x : ℝ} (hx : 0 < x) :
    (fun p : ℝ × ℝ => deltaJ (x*(p.1*p.2)) p.1 / (p.1*p.2)) =ᵐ[unit.prod unit]
    (fun p => deltaJ (1*p.1) (x*p.1*p.2) / (p.1*p.2)) := by
  have h : ∀ᵐ p ∂unit.prod unit, p.1 ∈ Ioo (0:ℝ) 1 ∧ p.2 ∈ Ioo (0:ℝ) 1 :=
    (Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (ae_restrict_mem measurableSet_Ioo)).and
      (Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually (ae_restrict_mem measurableSet_Ioo))
  filter_upwards [h] with p hp
  simp only [deltaJ, one_mul, ← mul_assoc,
    obsJ_diff_swap (mul_pos (mul_pos hx hp.1.1) hp.2.1) hp.1.1]

private theorem lower_triangle {x : ℝ} (hx : 0 < x) :
    Integrable (fun p : ℝ × ℝ => deltaJ (x*p.1) (p.1*p.2) / (p.1*p.2)) (unit.prod unit) ∧
    (∫ p : ℝ × ℝ, deltaJ (x*p.1) (p.1*p.2) / (p.1*p.2) ∂unit.prod unit) =
      J x 1 - Scalar.T 1 := by
  simpa only [one_mul] using triangle_delta hx zero_lt_one

private theorem upper_triangle {x : ℝ} (hx : 0 < x) :
    Integrable (fun p : ℝ × ℝ => deltaJ (x*(p.1*p.2)) p.1 / (p.1*p.2)) (unit.prod unit) ∧
    (∫ p : ℝ × ℝ, deltaJ (x*(p.1*p.2)) p.1 / (p.1*p.2) ∂unit.prod unit) =
      J 1 x - Scalar.T x := by
  obtain ⟨hi, he⟩ := triangle_delta zero_lt_one hx
  exact ⟨hi.congr (swapped_triangle hx).symm, (integral_congr_ae (swapped_triangle hx)).trans he⟩

/-- The increment for the gamma score on the denominator splits at t = s.
The two triangles exchange the arguments of J. -/
theorem B_from_J {x : ℝ} (hx : 0 < x)
    (ho : ∀ y : ℝ, 0 < y → obsB y = ∫ t, (obsJ y t - Scalar.f t)/t ∂unit) :
    B x = J x 1 - Scalar.T 1 + J 1 x - Scalar.T x := by
  obtain ⟨h₁, e₁⟩ := lower_triangle hx
  obtain ⟨h₂, e₂⟩ := upper_triangle hx
  have he := (square_triangles (F := fun s t => deltaJ (x*s) t) (measurable_delta x) h₁ h₂).2
  calc
    _ = ∫ s, ∫ t, deltaJ (x*s) t / (s*t) ∂unit ∂unit := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [ho _ (mul_pos hx hs.1), ← integral_div]
      simp only [deltaJ, div_mul_eq_div_div_swap]
    _ = _ := by
      rw [he, ← integral_prod _ h₁, ← integral_prod _ h₂, e₁, e₂]
      ring

end LadderBox.Obs
end
