import LadderBox.ActiveDomination
import LadderBox.GammaRatio

/-!
# The two one-gap expectations

At zero shift the gamma variables have product exponential density. Integrate
these coordinates first, then use the marginal law of the single active
spacing. The ratio case is nonnegative, so its scalar integral supplies
the absolute integrability proof for Fubini as well.
-/

noncomputable section
namespace LadderBox.Ratio

open MeasureTheory Set Real Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {a b : κ} {x : ℝ}

private theorem cube_marginal (j : ι) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo 0 1)) :
    Integrable (fun y : ι → ℝ => g (y j)) (unitCube ι) ∧
    (∫ y : ι → ℝ, g (y j) ∂unitCube ι) = ∫ t in Ioo (0 : ℝ) 1, g t := by
  letI : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  exact ⟨integrable_comp_eval (X := fun _ : ι => ℝ)
      (μ := fun _ => volume.restrict (Ioo (0 : ℝ) 1)) (i := j) hg,
    integral_comp_eval (X := fun _ : ι => ℝ)
      (μ := fun _ => volume.restrict (Ioo (0 : ℝ) 1)) (i := j) hg.aestronglyMeasurable⟩

private theorem I_rescale (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => t⁻¹ * Scalar.f (x*t)) (Ioo 0 1) ∧
    (∫ t in Ioo (0 : ℝ) 1, t⁻¹ * Scalar.f (x*t)) = Scalar.I x := by
  have hi : IntervalIntegrable (fun t => Scalar.f (x*t)/(x*t)) volume 0 1 := by
    simpa only [zero_div, div_self hx.ne'] using
      ((Scalar.integrable_I hx).comp_mul_left (c := x))
  have he : EqOn (fun t => x * (Scalar.f (x*t)/(x*t))) (fun t => t⁻¹ * Scalar.f (x*t))
      (Ioo 0 1) := fun t ht => by
    have ht' := ht.1
    field_simp
  refine ⟨((hi.const_mul x).1.mono_set Ioo_subset_Ioc_self).congr_fun he measurableSet_Ioo, ?_⟩
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun u => Scalar.f u/u) x
  rw [mul_zero, mul_one, smul_eq_mul, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← integral_const_mul] at h
  exact (setIntegral_congr_fun measurableSet_Ioo he).symm.trans h

private theorem unitLog_int :
    IntegrableOn (fun y : ℝ => y⁻¹ * log (1+y)) (Ioo 0 1) := by
  have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 1) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  refine hi.integrable.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  have h₀ := hy.1
  rw [norm_of_nonneg (mul_nonneg (inv_pos.mpr h₀).le
    (log_nonneg (le_add_of_nonneg_right h₀.le)))]
  exact (mul_le_mul_of_nonneg_left (show log (1+y) ≤ y by
    simpa using log_le_sub_one_of_pos (add_pos zero_lt_one h₀)) (inv_pos.mpr h₀).le).trans_eq
    (inv_mul_cancel₀ h₀.ne')

theorem oneGap_unit_integrable (κ : Type*) [Fintype κ] (j : ι) :
    Integrable (fun w : (κ → ℝ) × (ι → ℝ) =>
      (∏ i, exp (-w.1 i)) * ((w.2 j)⁻¹ * log (1 + w.2 j))) (ladderMeasure κ ι) :=
  (gamma_integrable κ).mul_prod (cube_marginal j unitLog_int).1

theorem oneGap_unit (κ : Type*) [Fintype κ] (j : ι) :
    (∫ w : (κ → ℝ) × (ι → ℝ), (∏ i, exp (-w.1 i)) *
      ((w.2 j)⁻¹ * log (1 + w.2 j)) ∂ladderMeasure κ ι) =
      ∫ y in Ioo (0 : ℝ) 1, y⁻¹ * log (1+y) := by
  rw [ladderMeasure, integral_prod_mul (fun u : κ → ℝ => ∏ i, exp (-u i))
      (fun y : ι → ℝ => (y j)⁻¹ * log (1 + y j)), gamma_mass, one_mul]
  exact (cube_marginal j unitLog_int).2

private def activeRatio (j : ι) (a b : κ) (x : ℝ) (w : (κ → ℝ) × (ι → ℝ)) :=
  (∏ i, exp (-w.1 i)) * ((w.2 j)⁻¹ * log (1 + w.2 j * (x * w.1 a / w.1 b)))

omit [Fintype ι] in
private theorem conditional_ratio (j : ι) (hab : a ≠ b) (hx : 0 < x) (y : ι → ℝ) (hy : 0 < y j) :
    Integrable (fun u => activeRatio j a b x (u,y)) (positiveOrthant κ) ∧
    (∫ u, activeRatio j a b x (u,y) ∂positiveOrthant κ) = (y j)⁻¹ * Scalar.f (x * y j) := by
  have he : (fun u : κ → ℝ => activeRatio j a b x (u,y)) =
      (fun u => (y j)⁻¹ * ((∏ i, exp (-u i)) * log (1 + (x*y j)*(u a/u b)))) := by
    ext u
    simp only [activeRatio, mul_div_assoc, mul_left_comm, mul_assoc]
  rw [he, integral_const_mul, gamma_log_expectation hab (mul_pos hx hy)]
  exact ⟨(gamma_log_integrable hab (mul_pos hx hy)).const_mul _, rfl⟩

theorem oneGap_ratio_integrable (j : ι) (hab : a ≠ b) (hx : 0 < x) :
    Integrable (fun w : (κ → ℝ) × (ι → ℝ) =>
      (∏ i, exp (-w.1 i)) * ((w.2 j)⁻¹ * log (1 + w.2 j * (x * w.1 a / w.1 b))))
        (ladderMeasure κ ι) := by
  have hm : Measurable (activeRatio j a b x) := by unfold activeRatio; fun_prop
  have cond := conditional_ratio j hab hx
  change Integrable (activeRatio j a b x) (ladderMeasure κ ι)
  refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    ⟨(ae_unitCube ι).mono (fun y hy => (cond y (hy j).1).1), ?_⟩
  refine (cube_marginal j (I_rescale hx).1).1.congr ?_
  filter_upwards [ae_unitCube ι] with y hy
  rw [← (cond y (hy j).1).2]
  refine integral_congr_ae ?_
  filter_upwards [ae_positiveOrthant κ] with u hu
  have hy' := (hy j).1
  exact (norm_of_nonneg (show 0 ≤ activeRatio j a b x (u,y) from
    mul_nonneg (prod_nonneg (fun i _ => (exp_pos _).le))
      (mul_nonneg (inv_pos.mpr hy').le (log_nonneg (le_add_of_nonneg_right
        (mul_pos hy' (div_pos (mul_pos hx (hu a)) (hu b))).le))))).symm

theorem oneGap_ratio (j : ι) (hab : a ≠ b) (hx : 0 < x) :
    (∫ w : (κ → ℝ) × (ι → ℝ), (∏ i, exp (-w.1 i)) *
      ((w.2 j)⁻¹ * log (1 + w.2 j * (x * w.1 a / w.1 b))) ∂ladderMeasure κ ι) =
      Scalar.I x := by
  have hi : Integrable (activeRatio j a b x) (ladderMeasure κ ι) :=
    oneGap_ratio_integrable j hab hx
  have cond := conditional_ratio j hab hx
  exact (integral_prod_symm (activeRatio j a b x) hi).trans
    ((integral_congr_ae ((ae_unitCube ι).mono fun y hy => (cond y (hy j).1).2)).trans
      ((cube_marginal j (I_rescale hx).1).2.trans (I_rescale hx).2))

end LadderBox.Ratio
