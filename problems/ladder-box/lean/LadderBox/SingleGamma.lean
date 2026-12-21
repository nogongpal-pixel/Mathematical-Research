import LadderBox.ScoreProjection
import LadderBox.GammaTriple
import LadderBox.OffDiagonal
import LadderBox.UnitProfile
import LadderBox.SingleSiteEval

/-! # Cubic one-gap evaluations with product exponential weights -/
noncomputable section
namespace LadderBox.Obs
open Real MeasureTheory Set Finset Ratio

theorem scoreMean_ratio {κ : Type*} [Fintype κ] (β : κ → ℝ) (D : ℝ)
    {a b : κ} (hab : a ≠ b) {t : ℝ} (ht : 0 < t) :
    scoreMean β D (fun w => ell t (w a, w b)) =
      D * Scalar.f t + β a * obsA t + β b * obsB t - obsK t := by
  classical
  let H (i : κ) := (if i = a then obsA t else 0) + (if i = b then obsB t else 0)
  let g (w : κ → ℝ) := ell t (w a, w b)
  have hg : Integrable (fun w => mass w * g w) (positiveOrthant κ) ∧
      (∫ w, mass w * g w ∂positiveOrthant κ) = Scalar.f t := by
    simp only [mass, g, ell, mul_div_assoc]
    exact ⟨gamma_log_integrable hab ht, gamma_log_expectation hab ht⟩
  have hh := gamma_pair hab (g := fun u => ell t u ^ 2) (fixedK ht)
  have hc (i : κ) :
      Integrable (fun w => mass w * (centered (w i) * g w)) (positiveOrthant κ) ∧
      (∫ w, mass w * (centered (w i) * g w) ∂positiveOrthant κ) = H i := by
    by_cases ha : i = a
    · subst i
      simp only [H, if_pos, hab, if_false, add_zero]
      exact gamma_pair hab (g := fun u => centered u.1 * ell t u) (fixedA ht)
    by_cases hb : i = b
    · subst i
      simp only [H, if_pos, ha, if_false, zero_add]
      exact gamma_pair hab (g := fun u => centered u.2 * ell t u) (fixedB ht)
    simp only [H, if_neg ha, if_neg hb, zero_add]
    exact centered_rest hab (Ne.symm ha) (Ne.symm hb) ht
  have hsum : (∑ i, β i * H i) = β a * obsA t + β b * obsB t := by
    simp [H, mul_add, sum_add_distrib]
  have he : (∫ w, mass w * g w ^ 2 ∂positiveOrthant κ) = obsK t := hh.2
  rw [scoreMean_eq β D g H hg.1 hh.1 hc, hg.2, he, hsum]
  ring

private theorem plus {f g : ℝ → ℝ} (hf : Integrable f unit) (hg : Integrable g unit) :
    Integrable (fun s => f s + g s) unit := hf.add hg

theorem ratio_profile {z : ℝ} (hz : 0 < z) (L c u v : ℝ) :
    (∫ s, ((L + c*log s)*Scalar.f (z*s) + u * obsA (z*s) +
        v*obsB (z*s) - obsK (z*s))/s ∂unit) =
      L*Scalar.I z + u*A z + v*B z - K z - c*Scalar.T z := by
  have hs := rescale hz (Scalar.integrable_I hz)
  have hl := log_f_integral hz
  have h₁ := hs.1.const_mul (L-c*log z)
  have h₂ := hl.1.const_mul c
  have h₃ := (integralA hz).const_mul u
  have h₄ := (integralB hz).const_mul v
  trans ∫ s, ((L-c*log z)*(Scalar.f (z*s)/s) + c*(log (z*s)*Scalar.f (z*s)/s) +
    u*(obsA (z*s)/s) + v*(obsB (z*s)/s) - obsK (z*s)/s) ∂unit
  · refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun s hs' => ?_)
    simp only [log_mul hz.ne' hs'.1.ne']
    ring
  rw [integral_sub (plus (plus (plus h₁ h₂) h₃) h₄) (integralK hz),
    integral_add (plus (plus h₁ h₂) h₃) h₄, integral_add (plus h₁ h₂) h₃, integral_add h₁ h₂,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    hs.2, hl.2]
  unfold A B K Scalar.I
  ring

end LadderBox.Obs
namespace LadderBox.OrderedGaps
open Real MeasureTheory Set Obs
open LadderBox.Sector (zetaNat)
variable {n k p : ℕ} {x : ℝ}

theorem single_ratio (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x) (a : Gap n)
    {i j : Option (Fin n)} (hij : i ≠ j) {z : ℝ} (hz : 0 < z)
    (h : ∀ t : Option (Fin n) → ℝ, (∀ m, 0 < t m) → singletonCoeff k p x t a = z * t i / t j) :
    singleContribution n k p x a = gapRate n k p a *
      ((2*(k:ℝ)-n)*log x * Scalar.I z + sectorShift n k i * A z +
        sectorShift n k j * B z - K z - gapRate n k p a * Scalar.T z) := by
  rw [single_rule hkp hpn hx a (fun s t => ell (z*s) (t i, t j))
    (by unfold Function.uncurry ell; fun_prop)
    (fun t ht s => by rw [h t ht]; simp only [ell]; congr 2; ring)]
  refine congrArg (gapRate n k p a * ·) (Eq.trans ?_ (ratio_profile hz _ _ _ _))
  refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => ?_)
  simp only [scoreMean_ratio _ _ hij (mul_pos hz hs.1)]

theorem single_unit (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x) (a : Gap n)
    (h : ∀ t : Option (Fin n) → ℝ, (∀ m, 0 < t m) → singletonCoeff k p x t a = 1) :
    singleContribution n k p x a = gapRate n k p a *
      ((2*(k:ℝ)-n)*log x*zetaNat 2/2 - zetaNat 3/4 - gapRate n k p a * (3*zetaNat 3/4)) := by
  rw [single_rule hkp hpn hx a (fun s _ => log (1+s))
    (by unfold Function.uncurry; fun_prop)
    (fun t ht s => by rw [h t ht, mul_one])]
  simp only [scoreMean_const, unit_profile]

theorem single_off (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x) (a : Gap n)
    (h : ∀ t : Option (Fin n) → ℝ, (∀ m, 0 < t m) → singletonCoeff k p x t a = 0) :
    singleContribution n k p x a = 0 := by
  rw [single_rule hkp hpn hx a (fun _ _ => 0)
    (by unfold Function.uncurry; fun_prop) (fun t ht s => by simp [h t ht])]
  simp [scoreMean_const]

theorem single_eq {v : Rates.Values} (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x)
    (hA : v.A = A x) (hA' : v.A' = A x⁻¹)
    (hB : v.B = B x) (hB' : v.B' = B x⁻¹)
    (hK : v.K = K x) (hK' : v.K' = K x⁻¹)
    (hW : A 1 + B 1 + K 1 = zetaNat 3)
    (a : Gap n) : singleContribution n k p x a = singleEntry n k p x v a :=
  single_eq_of_reductions hx hA hA' hB hB' hK hK' hW a
    (fun h _ hz => single_ratio hkp hpn hx a h hz)
    (single_unit hkp hpn hx a) (single_off hkp hpn hx a)

end LadderBox.OrderedGaps
end
