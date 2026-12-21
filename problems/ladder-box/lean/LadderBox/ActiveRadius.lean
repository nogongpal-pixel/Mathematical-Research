import LadderBox.ActiveDomination

noncomputable section
namespace LadderBox
open MeasureTheory Real Finset Filter
open scoped Topology

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- For any finite support and linear shifts, a common disk exists.
One can fix the fractional power at one quarter. -/
theorem activeWeight_exists {S : Finset ι} (hS : S.Nonempty)
    (β : κ → ℝ) (rate : ι → ℝ) (n : ℕ) (C : ℝ) :
    ∃ R η : ℝ, 0 < R ∧ 0 < η ∧ η ≤ 1 ∧
    ∃ B : ((κ → ℝ) × (ι → ℝ)) → ℝ, Integrable B (ladderMeasure κ ι) ∧
      ∀ᵐ w ∂ladderMeasure κ ι, (∀ i, 0 < w.1 i) ∧ (∀ j, w.2 j ∈ Set.Ioo (0 : ℝ) 1) ∧
        ∀ K : ℝ, 0 ≤ K → 1 + K ≤ C * exp (2 * gammaLogSize w.1) →
        ∀ q : ℂ, ‖q‖ < R → ‖activeWeight S β rate q w‖ *
          (1 + K) ^ (2 * n * ‖q‖ + η) * (∏ j ∈ S, w.2 j ^ (η / S.card)) ≤ B w :=
  let b := ∑ i, |β i|
  let L := ∑ j ∈ S, |rate j|
  let η := (1 : ℝ) / 4
  have hη : 0 < η := by norm_num [η]
  have h₁ : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  have hgap : ∀ᶠ u : ℝ in 𝓝[>] 0, L * u < η / S.card :=
    ((show ContinuousAt (fun u => L * u) (0 : ℝ) from
      continuousAt_const.mul continuousAt_id).tendsto.eventually_lt_const
      (show L * 0 < η / S.card by
        simpa only [mul_zero] using div_pos hη (Nat.cast_pos.mpr (card_pos.mpr hS)))).filter_mono
        nhdsWithin_le_nhds
  have hshape : ∀ᶠ u : ℝ in 𝓝[>] 0, b * u + 2 * (2 * n * u + η) < 1 :=
    ((show ContinuousAt (fun u => b * u + 2 * (2 * n * u + η)) (0 : ℝ) by
      fun_prop).tendsto.eventually_lt_const
      (show b * 0 + 2 * (2 * (n : ℝ) * 0 + η) < 1 by norm_num [η])).filter_mono
        nhdsWithin_le_nhds
  (h₁.and (hgap.and hshape)).exists.elim fun R hR =>
    ⟨R, η, hR.1, hη, by norm_num [η], activeWeight_dominated C hR.1 hη
      (show 0 ≤ b from sum_nonneg fun _ _ => abs_nonneg _)
      (fun i => single_le_sum (f := fun k => |β k|) (fun _ _ => abs_nonneg _) (mem_univ i))
      (fun j hj => single_le_sum (f := fun k => |rate k|) (fun _ _ => abs_nonneg _) hj)
      hR.2.1 hR.2.2⟩

/-- Restricting the entire shift to real parameters recovers the Gamma density. -/
theorem shiftedGamma_real_ae (β : κ → ℝ) (q : ℝ) :
    shiftedGamma β (q : ℂ) =ᵐ[positiveOrthant κ]
      fun t => ((∏ i, gammaFactor (β i * q) (t i) : ℝ) : ℂ) :=
  (ae_positiveOrthant κ).mono fun t ht =>
    (prod_congr (s₁ := univ) (s₂ := univ) (f := fun i =>
       Complex.exp (-(t i : ℂ) + (β i : ℂ) * (q : ℂ) * (Real.log (t i) : ℂ)))
       (g := fun i => ((gammaFactor (β i * q) (t i) : ℝ) : ℂ)) rfl fun i _ => by
      simp only [gammaFactor, rpow_def_of_pos (ht i), mul_comm (log (t i)),
        Complex.exp_add, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]).trans
      (Complex.ofReal_prod _ _).symm

theorem shiftedGamma_real_integrable (β : κ → ℝ) (q : ℝ)
    (h : ∀ i, 0 < 1 + β i * q) :
    Integrable (shiftedGamma β (q : ℂ)) (positiveOrthant κ) :=
  (gammaProduct_integrable (a := fun i => β i * q)
    (fun i => by linarith [h i])).ofReal.congr (shiftedGamma_real_ae β q).symm

theorem shiftedGamma_real_integral (β : κ → ℝ) (q : ℝ)
    (h : ∀ i, 0 < 1 + β i * q) :
    (∫ t, shiftedGamma β (q : ℂ) t ∂positiveOrthant κ) =
      ((∏ i, Real.Gamma (1 + β i * q) : ℝ) : ℂ) :=
  calc
    _ = _ := integral_congr_ae (shiftedGamma_real_ae β q)
    _ = ((∫ t, ∏ i, gammaFactor (β i * q) (t i) ∂positiveOrthant κ : ℝ) : ℂ) :=
      integral_complex_ofReal
    _ = _ := congrArg Complex.ofReal ((gammaProduct_integral (a := fun i => β i * q)
      (fun i => by linarith [h i])).trans (prod_congr rfl fun _ _ =>
        congrArg Real.Gamma (add_comm _ _)))

end LadderBox
end
