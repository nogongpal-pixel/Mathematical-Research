import LadderBox.Observables
import LadderBox.Score

/-! # Convolution of two exponentials with different scales -/
noncomputable section
namespace LadderBox.Obs
open MeasureTheory Real Function Set
open scoped Topology
variable {t : ℝ} {g : ℝ → ℝ}

private def wedge (t : ℝ) (g : ℝ → ℝ) (u v : ℝ) :=
  if t*u < v then exp ((t-1)*u) * (exp (-v) * g v) else 0

private theorem slice_wedge (ht : 0 < t) (hne : t ≠ 1) {v : ℝ} (hv : 0 < v) (g : ℝ → ℝ) :
    Integrable (fun u => wedge t g u v) Ratio.ray ∧
    (∫ u, wedge t g u v ∂Ratio.ray) = Score.density t v * g v := by
  have he : (fun u => wedge t g u v) =
      (Iio (v/t)).indicator (fun u => exp ((t-1)*u) * (exp (-v) * g v)) := by
    ext u
    simp only [wedge, indicator, mem_Iio, lt_div_iff₀' ht]
  rw [he, integrable_indicator_iff measurableSet_Iio, integral_indicator measurableSet_Iio,
    IntegrableOn, Ratio.ray, Measure.restrict_restrict measurableSet_Iio,
    inter_comm, Ioi_inter_Iio]
  refine ⟨(ContinuousOn.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self, ?_⟩
  rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (div_pos hv ht).le,
    intervalIntegral.integral_comp_mul_left exp (sub_ne_zero.mpr hne),
    integral_exp, smul_eq_mul, mul_zero, exp_zero, Score.density]
  have h : exp ((t-1)*(v/t)) * exp (-v) = exp (-v/t) := by
    rw [← exp_add]
    congr 1
    field_simp
    ring
  rw [show 1-t = -(t-1) by ring]
  field_simp [sub_ne_zero.mpr hne]
  simp only [mul_div_assoc, neg_div] at h ⊢
  linear_combination g v * h

private theorem norm_wedge (t u v : ℝ) (g : ℝ → ℝ) :
    ‖wedge t g u v‖ = wedge t (fun z => ‖g z‖) u v := by
  unfold wedge
  split <;> simp [norm_mul, Real.norm_of_nonneg (exp_pos _).le]

private theorem shift_wedge (t u : ℝ) (h : 0 < t*u) (g : ℝ → ℝ) :
    (Integrable (wedge t g u) Ratio.ray →
      Integrable (fun z => weight (u,z) * g (z + t*u)) Ratio.ray) ∧
    (∫ z, weight (u,z) * g (z + t*u) ∂Ratio.ray) =
      ∫ v, wedge t g u v ∂Ratio.ray := by
  have hp := (measurePreserving_add_right (volume : Measure ℝ) (t*u)).restrict_preimage
    (measurableSet_Ioi (a := t*u))
  rw [show (fun z => z + t*u) ⁻¹' Ioi (t*u) = Ioi 0 by ext z; simp] at hp
  let F (v : ℝ) := exp ((t-1)*u) * (exp (-v) * g v)
  have he : (fun z => weight (u,z) * g (z + t*u)) = F ∘ (fun z => z + t*u) := by
    ext z
    simp only [weight, comp_apply, F, ← mul_assoc, ← exp_add]
    ring_nf
  have hrel : wedge t g u = (Ioi (t*u)).indicator F := rfl
  rw [he, hrel, integral_indicator measurableSet_Ioi, integrable_indicator_iff measurableSet_Ioi,
    IntegrableOn, Ratio.ray, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_self_of_subset_left (Ioi_subset_Ioi h.le)]
  exact ⟨(hp.integrable_comp_emb (MeasurableEquiv.addRight (t*u)).measurableEmbedding).mpr,
    hp.integral_comp (MeasurableEquiv.addRight (t*u)).measurableEmbedding F⟩

theorem density_nonneg (ht : 0 < t) (hne : t ≠ 1) {v : ℝ} (hv : 0 < v) :
    0 ≤ Score.density t v := by
  have h := (slice_wedge ht hne hv (fun _ => 1)).2
  rw [mul_one] at h
  rw [← h]
  exact integral_nonneg (fun u => by unfold wedge; split <;> positivity)

theorem convolution (ht : 0 < t) (hne : t ≠ 1) (hg : Measurable g)
    (hi : Integrable (fun w => Score.density t w * g w) Ratio.ray) :
    Integrable (fun u => weight u * g (u.2 + t*u.1)) rays ∧
    (∫ u, weight u * g (u.2 + t*u.1) ∂rays) =
      ∫ w, Score.density t w * g w ∂Ratio.ray := by
  have hm : Measurable (uncurry (wedge t g)) := by
    unfold uncurry wedge
    exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const
  have hj : Integrable (uncurry (wedge t g)) rays := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr
      ⟨(ae_restrict_mem measurableSet_Ioi).mono fun v hv => (slice_wedge ht hne hv g).1, ?_⟩
    refine hi.norm.congr ((ae_restrict_mem measurableSet_Ioi).mono fun v hv => ?_)
    simp only [uncurry, norm_wedge, (slice_wedge ht hne hv _).2, norm_mul,
      Real.norm_of_nonneg (density_nonneg ht hne hv)]
  have hi' : Integrable (fun u => weight u * g (u.2 + t*u.1)) rays := by
    refine (integrable_prod_iff (show Measurable (fun u => weight u * g (u.2 + t*u.1))
      by unfold weight; fun_prop).aestronglyMeasurable).mpr ?_
    have h := (integrable_prod_iff hm.aestronglyMeasurable).mp hj
    refine ⟨((ae_restrict_mem measurableSet_Ioi).and h.1).mono fun u hu =>
      (shift_wedge t u (mul_pos ht hu.1) g).1 hu.2, ?_⟩
    refine h.2.congr ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hw (z : ℝ) : 0 ≤ weight (u,z) := by unfold weight; positivity
    simp only [uncurry, norm_wedge, norm_mul, Real.norm_of_nonneg (hw _)]
    exact (shift_wedge t u (mul_pos ht hu) (fun v => ‖g v‖)).2.symm
  refine ⟨hi', ?_⟩
  rw [rays, integral_prod _ hi']
  refine Eq.trans (integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono
    fun u hu => (shift_wedge t u (mul_pos ht hu) g).2)) ?_
  rw [integral_integral_swap hj]
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun v hv =>
    (slice_wedge ht hne hv g).2)

end LadderBox.Obs
end
