import LadderBox.GammaDominance
import LadderBox.Ratio

/-!
# Ratios under finite products of unit exponentials

Separate the denominator and numerator from the remaining positive
coordinates. The latter have total mass one, including the empty product.
-/

noncomputable section
namespace LadderBox.Ratio
open MeasureTheory Real Function

theorem gamma_mass (κ : Type*) [Fintype κ] :
    (∫ w : κ → ℝ, ∏ i, exp (-w i) ∂positiveOrthant κ) = 1 :=
  (integral_fintype_prod_eq_pow (ι := κ) (μ := ray) (fun x => exp (-x))).trans
    (by rw [ray, integral_exp_neg_Ioi_zero, one_pow])

theorem gamma_integrable (κ : Type*) [Fintype κ] :
    Integrable (fun w : κ → ℝ => ∏ i, exp (-w i)) (positiveOrthant κ) :=
  of_not_not fun hn => one_ne_zero ((gamma_mass κ).symm.trans (integral_undef hn))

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

private theorem splitPair_density [Fintype κ] (hab : a ≠ b) (g : ℝ → ℝ) (w : κ → ℝ) :
    (∏ i, exp (-w i)) * g (w a / w b) =
      uncurry (joint g) (splitPair hab w).1 *
      ∏ i, exp (-(splitPair hab w).2 i) := by
  rw [splitOne_density b w,
    splitOne_density (⟨a, hab⟩ : {i : κ // i ≠ b}) (splitOne b w).2]
  change exp (-w b) * (exp (-w a) * ∏ i, exp (-(splitPair hab w).2 i)) * g (w a / w b)
    = exp (-w a - w b) * g (w a / w b) * ∏ i, exp (-(splitPair hab w).2 i)
  rw [sub_eq_add_neg, exp_add]
  ac_rfl

end Split


variable {κ : Type*} [Fintype κ] {a b : κ} {g : ℝ → ℝ} {t : ℝ}

/-- An integrable ratio test on the pair remains integrable in any larger system. -/
theorem product_joint_integrable (hab : a ≠ b)
    (hg : Integrable (uncurry (joint g)) (ray.prod ray)) :
    Integrable (fun w : κ → ℝ => (∏ i, exp (-w i)) * g (w a / w b))
      (positiveOrthant κ) := by
  classical
  simp_rw [splitPair_density hab g]
  exact (splitPair_preserves hab).integrable_comp_of_integrable
    (hg.mul_prod (gamma_integrable (Rest hab)))

/-- Marginalization of the unused coordinates, with the denominator first. -/
theorem product_joint_eq (hab : a ≠ b)
    (hg : Integrable (uncurry (joint g)) (ray.prod ray)) :
    (∫ w : κ → ℝ, (∏ i, exp (-w i)) * g (w a / w b) ∂positiveOrthant κ) =
      ∫ v, ∫ u, exp (-u - v) * g (u / v) ∂ray ∂ray := by
  classical
  simp_rw [splitPair_density hab g]
  rw [(splitPair_preserves hab).integral_comp'
        (fun z => uncurry (joint g) z.1 * ∏ i, exp (-z.2 i)),
      integral_prod_mul (uncurry (joint g)) (fun w : Rest hab → ℝ => ∏ i, exp (-w i)),
      gamma_mass, mul_one, integral_prod _ hg]
  rfl

theorem gamma_log_integrable (hab : a ≠ b) (ht : 0 < t) :
    Integrable (fun w : κ → ℝ => (∏ i, exp (-w i)) * log (1 + t * (w a / w b)))
      (positiveOrthant κ) :=
  product_joint_integrable hab (log_integrable ht)

theorem gamma_log_expectation (hab : a ≠ b) (ht : 0 < t) :
    (∫ w : κ → ℝ, (∏ i, exp (-w i)) * log (1 + t * (w a / w b)) ∂positiveOrthant κ) =
      Scalar.f t :=
  (product_joint_eq hab (log_integrable ht)).trans (log_expectation ht)

end LadderBox.Ratio
end
