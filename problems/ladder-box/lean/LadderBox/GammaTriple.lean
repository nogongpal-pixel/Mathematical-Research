import LadderBox.JBounds
import LadderBox.GammaRatio

/-! # Three distinct coordinates of the product exponential distribution -/
noncomputable section
namespace LadderBox.Obs
open Real MeasureTheory Ratio Set

section Split
variable {κ : Type*} [DecidableEq κ]

private def splitOne (b : κ) : (κ → ℝ) ≃ᵐ ℝ × ({i : κ // i ≠ b} → ℝ) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ => ℝ) (· = b)).trans
    ((MeasurableEquiv.piUnique (fun _ : {i : κ // i = b} => ℝ)).prodCongr
      (MeasurableEquiv.refl _))

private theorem splitOne_preserves [Fintype κ] (b : κ) :
    MeasurePreserving (splitOne b) (positiveOrthant κ)
      (ray.prod (positiveOrthant {i : κ // i ≠ b})) :=
  letI : Fintype {i : κ // i = b} := Subtype.fintype (· = b)
  ((measurePreserving_piUnique (fun _ : {i : κ // i = b} => ray)).prod
      (MeasurePreserving.id (positiveOrthant {i : κ // i ≠ b}))).comp
    (measurePreserving_piEquivPiSubtypeProd (fun _ : κ => ray) (· = b))

private theorem splitOne_density [Fintype κ] (b : κ) (w : κ → ℝ) :
    (∏ i, exp (-w i)) = exp (-w b) *
      ∏ i : {i : κ // i ≠ b}, exp (-(splitOne b w).2 i) := by
  letI : Fintype {i : κ // i = b} := Subtype.fintype (· = b)
  rw [← Fintype.prod_subtype_mul_prod_subtype (· = b) (fun i => exp (-w i)),
    Fintype.prod_unique]
  rfl

variable {a b : κ}
private abbrev Rest (hab : a ≠ b) :=
  {i : {j : κ // j ≠ b} // i ≠ ⟨a, hab⟩}

private def splitPair (hab : a ≠ b) :
    (κ → ℝ) ≃ᵐ (ℝ × ℝ) × (Rest hab → ℝ) :=
  ((splitOne b).trans ((MeasurableEquiv.refl ℝ).prodCongr
    (splitOne (⟨a, hab⟩ : {i : κ // i ≠ b})))).trans MeasurableEquiv.prodAssoc.symm

private theorem splitPair_preserves [Fintype κ] (hab : a ≠ b) :
    MeasurePreserving (splitPair hab) (positiveOrthant κ)
      ((ray.prod ray).prod (positiveOrthant (Rest hab))) :=
  ((measurePreserving_prodAssoc ray ray (positiveOrthant (Rest hab))).symm _).comp
    (((MeasurePreserving.id ray).prod
      (splitOne_preserves (⟨a, hab⟩ : {i : κ // i ≠ b}))).comp (splitOne_preserves b))


variable {c : κ}

private def thirdIndex (hab : a ≠ b) (hcb : c ≠ b) (hca : c ≠ a) : Rest hab :=
  ⟨⟨c,hcb⟩, fun h => hca (congrArg Subtype.val h)⟩

private abbrev Other (hab : a ≠ b) (hcb : c ≠ b) (hca : c ≠ a) :=
  {j : Rest hab // j ≠ thirdIndex hab hcb hca}

private def splitTriple (hab : a ≠ b) (hcb : c ≠ b) (hca : c ≠ a) :
    (κ → ℝ) ≃ᵐ ((ℝ × ℝ) × ℝ) × (Other hab hcb hca → ℝ) :=
  ((splitPair hab).trans ((MeasurableEquiv.refl (ℝ × ℝ)).prodCongr
    (splitOne (thirdIndex hab hcb hca)))).trans MeasurableEquiv.prodAssoc.symm

private theorem triple_preserves [Fintype κ] (hab : a ≠ b) (hcb : c ≠ b) (hca : c ≠ a) :
    MeasurePreserving (splitTriple hab hcb hca) (positiveOrthant κ)
      (triples.prod (positiveOrthant (Other hab hcb hca))) :=
  ((measurePreserving_prodAssoc rays ray (positiveOrthant (Other hab hcb hca))).symm _).comp
    (((MeasurePreserving.id rays).prod
      (splitOne_preserves (thirdIndex hab hcb hca))).comp (splitPair_preserves hab))

private theorem triple_density [Fintype κ] (hab : a ≠ b) (hcb : c ≠ b) (hca : c ≠ a)
    (x y : ℝ) (w : κ → ℝ) :
    (∏ i, exp (-w i)) * log (1 + y*w c / (w a + x*w b)) =
      termJ x y (splitTriple hab hcb hca w).1 *
        ∏ i, exp (-(splitTriple hab hcb hca w).2 i) := by
  rw [splitOne_density b w,
    splitOne_density (⟨a, hab⟩ : {i : κ // i ≠ b}) (splitOne b w).2]
  change exp (-w b) * (exp (-w a) * ∏ i, exp (-(splitPair hab w).2 i)) *
    log (1 + y*w c / (w a + x*w b)) = _
  rw [splitOne_density (thirdIndex hab hcb hca) (splitPair hab w).2]
  change exp (-w b) * (exp (-w a) * (exp (-w c) *
      ∏ i, exp (-(splitTriple hab hcb hca w).2 i))) * log (1 + y*w c / (w a + x*w b)) =
    exp (-w b) * exp (-w a) * exp (-w c) * log (1 + y*w c / (w a + x*w b)) *
      ∏ i, exp (-(splitTriple hab hcb hca w).2 i)
  ac_rfl

end Split

private theorem marginal {κ : Type*} [Fintype κ] {ι : Type*} [Fintype ι]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    (e : (κ → ℝ) ≃ᵐ X × (ι → ℝ))
    (hp : MeasurePreserving e (positiveOrthant κ) (μ.prod (positiveOrthant ι)))
    (g : X → ℝ) (hg : Integrable g μ) (f : (κ → ℝ) → ℝ)
    (he : ∀ w, f w = g (e w).1 * ∏ i, exp (-(e w).2 i)) :
    Integrable f (positiveOrthant κ) ∧
      (∫ w, f w ∂positiveOrthant κ) = ∫ u, g u ∂μ := by
  rw [funext he]
  refine ⟨hp.integrable_comp_of_integrable (hg.mul_prod (gamma_integrable ι)), ?_⟩
  rw [hp.integral_comp' (fun z => g z.1 * ∏ i, exp (-z.2 i)),
    integral_prod_mul g (fun w : ι → ℝ => ∏ i, exp (-w i)),
    gamma_mass, mul_one]

/-- Marginalize all but the numerator, denominator and extra numerator in J. -/
theorem gamma_triple {κ : Type*} [Fintype κ] {a b c : κ} {x y : ℝ}
    (hab : a ≠ b) (hcb : c ≠ b) (hca : c ≠ a) (hx : 0 < x) (hy : 0 < y) :
    Integrable (fun w : κ → ℝ => (∏ i, exp (-w i)) * log (1 + y*w c / (w a + x*w b)))
      (positiveOrthant κ) ∧
    (∫ w : κ → ℝ, (∏ i, exp (-w i)) * log (1 + y*w c / (w a + x*w b))
      ∂positiveOrthant κ) = obsJ x y := by
  classical
  have hj : Integrable (termJ x y) triples := tripleJ hx hy
  rw [obsJ_eq hx hy]
  exact marginal (splitTriple hab hcb hca) (triple_preserves hab hcb hca)
    (termJ x y) hj _ (triple_density hab hcb hca x y)

theorem gamma_pair {κ : Type*} [Fintype κ] {a b : κ} {g : ℝ × ℝ → ℝ}
    (hab : a ≠ b) (hg : Integrable (fun u => weight u * g u) rays) :
    Integrable (fun w : κ → ℝ => (∏ i, exp (-w i)) * g (w a, w b)) (positiveOrthant κ) ∧
    (∫ w : κ → ℝ, (∏ i, exp (-w i)) * g (w a, w b) ∂positiveOrthant κ) =
      ∫ u, weight u * g u ∂rays := by
  classical
  have h := splitPair_preserves hab.symm
  have he (w : κ → ℝ) :
      (∏ i, exp (-w i)) * g (w a, w b) =
        (weight (splitPair hab.symm w).1 * g (splitPair hab.symm w).1) *
          ∏ i, exp (-(splitPair hab.symm w).2 i) := by
    rw [splitOne_density a w,
      splitOne_density (⟨b, hab.symm⟩ : {i : κ // i ≠ a}) (splitOne a w).2]
    change exp (-w a) * (exp (-w b) * ∏ i, exp (-(splitPair hab.symm w).2 i)) * g (w a,w b) =
      exp (-w a) * exp (-w b) * g (w a,w b) * ∏ i, exp (-(splitPair hab.symm w).2 i)
    ac_rfl
  exact marginal (splitPair hab.symm) h (fun u => weight u * g u) hg _ he

theorem fixedK {x : ℝ} (hx : 0 < x) :
    Integrable (fun u => weight u * ell x u ^ 2) rays := by
  letI : IsProbabilityMeasure unit := ⟨by simp [unit, Real.volume_Ioo]⟩
  obtain ⟨s, hs, hi⟩ := ((show ∀ᵐ s ∂unit, s ∈ Ioo (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioo).and
    (jointK hx).prod_right_ae).exists
  have hb := (integrableOn_exp_neg_Ioi 0).integrable
  have ho := ((hi.mul_const s).const_mul 2).add ((hb.mul_prod hb).mul_const (2 * log s ^ 2))
  refine ho.mono' (show Measurable (fun u => weight u * ell x u ^ 2)
    by unfold weight ell; fun_prop).aestronglyMeasurable ?_
  filter_upwards [ae_pos] with u hu
  have h₁ : 0 ≤ ell x u :=
    log_nonneg (le_add_of_nonneg_right (div_pos (mul_pos hx hu.1) hu.2).le)
  have hz : ell x u ≤ ell (x*s) u + -log s := by
    have hp := div_pos (mul_pos hx hu.1) hu.2
    have ht := div_pos (mul_pos (mul_pos hx hs.1) hu.1) hu.2
    rw [ell, ell, ← sub_eq_add_neg, ← log_div (by positivity) hs.1.ne']
    apply log_le_log (by positivity)
    rw [le_div_iff₀ hs.1, add_mul, one_mul, div_mul_eq_mul_div, mul_right_comm x]
    exact add_le_add_right hs.2.le _
  have hh : ell x u ^ 2 ≤ 2*(ell (x*s) u)^2 + 2*(log s)^2 := by
    nlinarith [pow_le_pow_left₀ h₁ hz 2, sq_nonneg (ell (x*s) u + log s)]
  have hw : 0 < weight u := mul_pos (exp_pos _) (exp_pos _)
  simp only [Pi.add_apply, div_mul_cancel₀ _ hs.1.ne',
    Real.norm_of_nonneg (mul_nonneg hw.le (sq_nonneg _))]
  exact (mul_le_mul_of_nonneg_left hh hw.le).trans_eq (by unfold weight; ring)

end LadderBox.Obs
end
