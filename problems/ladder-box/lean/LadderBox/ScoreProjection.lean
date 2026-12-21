import LadderBox.ObsEval
import LadderBox.BoundaryIntegral
import LadderBox.GammaRatio

/-! # Eliminating centered coordinates outside a one-gap logarithm -/
noncomputable section
namespace LadderBox.Obs
open Real MeasureTheory Set Finset Ratio

def mass {κ : Type*} [Fintype κ] (w : κ → ℝ) := ∏ i, exp (-w i)

section Split
variable {κ : Type*} [DecidableEq κ]
private def peel (b : κ) : (κ → ℝ) ≃ᵐ ℝ × ({i : κ // i ≠ b} → ℝ) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ => ℝ) (· = b)).trans
    ((MeasurableEquiv.piUnique (fun _ : {i : κ // i = b} => ℝ)).prodCongr
      (MeasurableEquiv.refl _))

private theorem peel_preserves [Fintype κ] (b : κ) :
    MeasurePreserving (peel b) (positiveOrthant κ)
      (ray.prod (positiveOrthant {i : κ // i ≠ b})) :=
  letI : Fintype {i : κ // i = b} := Subtype.fintype (· = b)
  ((measurePreserving_piUnique (fun _ : {i : κ // i = b} => ray)).prod
      (MeasurePreserving.id (positiveOrthant {i : κ // i ≠ b}))).comp
    (measurePreserving_piEquivPiSubtypeProd (fun _ : κ => ray) (· = b))

private theorem peel_density [Fintype κ] (b : κ) (w : κ → ℝ) :
    (∏ i, exp (-w i)) = exp (-w b) *
      ∏ i : {i : κ // i ≠ b}, exp (-(peel b w).2 i) := by
  letI : Fintype {i : κ // i = b} := Subtype.fintype (· = b)
  rw [← Fintype.prod_subtype_mul_prod_subtype (· = b) (fun i => exp (-w i)),
    Fintype.prod_unique]
  rfl


variable [Fintype κ]
private theorem centered_unused (c : κ) {g : ({i : κ // i ≠ c} → ℝ) → ℝ}
    (hi : Integrable (fun w => mass w * g w) (positiveOrthant {i : κ // i ≠ c})) :
    Integrable (fun w : κ → ℝ => mass w * (centered (w c) * g (peel c w).2))
      (positiveOrthant κ) ∧
    (∫ w : κ → ℝ, mass w * (centered (w c) * g (peel c w).2) ∂positiveOrthant κ) = 0 := by
  let u (y : ℝ) := exp (-y) * centered y
  let v (w : {i : κ // i ≠ c} → ℝ) := mass w * g w
  have hu : Integrable u ray := by
    simpa only [u, centered, pow_one] using score_pow_integrable 1
  have he (w : κ → ℝ) : mass w * (centered (w c) * g (peel c w).2) =
      u (peel c w).1 * v (peel c w).2 := by
    change mass w * _ = exp (-w c) * centered (w c) * (mass (peel c w).2 * g (peel c w).2)
    unfold mass
    rw [peel_density c w]
    ring
  simp_rw [he]
  refine ⟨(peel_preserves c).integrable_comp_of_integrable (hu.mul_prod hi), ?_⟩
  rw [(peel_preserves c).integral_comp' (fun p => u p.1 * v p.2), integral_prod_mul u v,
    show (∫ y, u y ∂ray) = 0 from score_first, zero_mul]

end Split

variable {κ : Type*} [Fintype κ]

theorem centered_const (c : κ) (d : ℝ) :
    Integrable (fun w : κ → ℝ => mass w * (centered (w c) * d)) (positiveOrthant κ) ∧
    (∫ w : κ → ℝ, mass w * (centered (w c) * d) ∂positiveOrthant κ) = 0 := by
  classical
  exact centered_unused c (g := fun _ => d) ((gamma_integrable _).mul_const _)

theorem centered_rest {a b c : κ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun w : κ → ℝ => mass w * (centered (w c) * ell t (w a, w b)))
      (positiveOrthant κ) ∧
    (∫ w : κ → ℝ, mass w * (centered (w c) * ell t (w a, w b)) ∂positiveOrthant κ) = 0 := by
  classical
  let i : {k : κ // k ≠ c} := ⟨a, hac⟩
  let j : {k : κ // k ≠ c} := ⟨b, hbc⟩
  have hij : i ≠ j := fun h => hab (congrArg Subtype.val h)
  refine centered_unused c (g := fun w => ell t (w i, w j)) ?_
  simp only [ell, mul_div_assoc, mass]
  exact gamma_log_integrable hij ht

/-- Integration with a linear combination of centered exponential scores. -/
def scoreMean (β : κ → ℝ) (D : ℝ) (g : (κ → ℝ) → ℝ) :=
   ∫ w, mass w * ((D + ∑ i, β i * centered (w i)) * g w - g w ^ 2) ∂positiveOrthant κ

theorem scoreMean_eq (β : κ → ℝ) (D : ℝ) (g : (κ → ℝ) → ℝ) (H : κ → ℝ)
    (hg : Integrable (fun w => mass w * g w) (positiveOrthant κ))
    (hh : Integrable (fun w => mass w * g w ^ 2) (positiveOrthant κ))
    (hc : ∀ i, Integrable (fun w => mass w * (centered (w i) * g w)) (positiveOrthant κ) ∧
      (∫ w, mass w * (centered (w i) * g w) ∂positiveOrthant κ) = H i) :
    scoreMean β D g = D * (∫ w, mass w * g w ∂positiveOrthant κ) +
      (∑ i, β i * H i) - (∫ w, mass w * g w ^ 2 ∂positiveOrthant κ) := by
  let f (i : κ) (w : κ → ℝ) := β i * (mass w * (centered (w i) * g w))
  have hf : ∀ i ∈ (univ : Finset κ), Integrable (f i) (positiveOrthant κ) :=
    fun i _ => (hc i).1.const_mul _
  have hh' : Integrable (fun w => D * (mass w * g w) + ∑ i, f i w) (positiveOrthant κ) :=
    (hg.const_mul D).add (integrable_finset_sum _ hf)
  have he (w : κ → ℝ) : mass w * ((D + ∑ i, β i * centered (w i)) * g w - g w ^ 2) =
      (D * (mass w * g w) + ∑ i, f i w) - mass w * g w ^ 2 := by
    simp only [mul_sub, add_mul, mul_add, sum_mul, mul_sum]
    congr 2
    · ring
    · exact sum_congr rfl fun i _ => by unfold f; ring
  unfold scoreMean
  simp_rw [he]
  rw [integral_sub hh' hh, integral_add (hg.const_mul D) (integrable_finset_sum _ hf),
    integral_const_mul, integral_finset_sum _ hf]
  have hi (i : κ) : (∫ w, f i w ∂positiveOrthant κ) = β i * H i := by
    rw [show f i = fun w => β i * (mass w * (centered (w i) * g w)) from rfl,
      integral_const_mul, (hc i).2]
  simp only [hi]

theorem scoreMean_const (β : κ → ℝ) (D d : ℝ) :
    scoreMean β D (fun _ => d) = D*d - d^2 := by
  rw [scoreMean_eq β D (fun _ => d) (fun _ => 0)
    ((gamma_integrable κ).mul_const _) ((gamma_integrable κ).mul_const _)
    (fun i => centered_const i d)]
  simp only [mass, integral_mul_const, gamma_mass, one_mul, mul_zero, sum_const_zero, add_zero]


end LadderBox.Obs

namespace LadderBox.OrderedGaps
open MeasureTheory Real Set Finset Obs

variable {n k p : ℕ} {x : ℝ}

theorem shift_sum (hk : k ≤ n) : (∑ i, sectorShift n k i) = -(n:ℝ) := by
  let f (i : ℕ) := if i < k then (1:ℝ) else -1
  have h := Finset.sum_range_add f k (n-k)
  rw [Nat.add_sub_of_le hk] at h
  have hl : (∑ x ∈ range k, f x) = ∑ _x ∈ range k, (1:ℝ) :=
    sum_congr rfl fun x hx => by simp [f, mem_range.mp hx]
  have hr : (∑ x ∈ range (n-k), f (k+x)) = ∑ _x ∈ range (n-k), (-1:ℝ) :=
    sum_congr rfl fun x _ => by simp [f]
  rw [Fintype.sum_option]
  change -2*(k:ℝ) + (∑ i : Fin n, f i) = _
  rw [Fin.sum_univ_eq_sum_range f n, h, hl, hr, sum_const, sum_const, card_range, card_range,
    nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hk]
  ring

private theorem center_shift (hk : k ≤ n) (t : Option (Fin n) → ℝ) (x : ℝ) :
    tiltScore n k x + gammaScore (sectorShift n k) t =
      (2*(k:ℝ)-n)*log x + ∑ i, sectorShift n k i * centered (t i) := by
  simp only [tiltScore, gammaScore, centered, mul_add, sum_add_distrib, ← sum_mul,
    shift_sum hk]
  ring

private theorem single_meas (β : Option (Fin n) → ℝ) (L c : ℝ)
    (G : ℝ → (Option (Fin n) → ℝ) → ℝ) (hG : Measurable (Function.uncurry G)) :
    Measurable (fun s => scoreMean β (L + c * log s) (G s) / s) := by
  have hm : Measurable (fun p : ℝ × (Option (Fin n) → ℝ) =>
      mass p.2 * ((L + c * log p.1 + ∑ i, β i * centered (p.2 i)) *
        Function.uncurry G p - Function.uncurry G p ^ 2)) := by
    unfold mass centered
    fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right'
    (ν := positiveOrthant (Option (Fin n)))).measurable.div measurable_id


theorem single_rule (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x) (a : Gap n)
    (G : ℝ → (Option (Fin n) → ℝ) → ℝ) (hG : Measurable (Function.uncurry G))
    (he : ∀ t : Option (Fin n) → ℝ, (∀ i, 0 < t i) → ∀ s : ℝ,
      log (1+s * singletonCoeff k p x t a) = G s t) :
    singleContribution n k p x a = gapRate n k p a *
      ∫ s, scoreMean (sectorShift n k)
        ((2*(k:ℝ)-n)*log x + gapRate n k p a * log s) (G s) / s ∂unit := by
  let L := (2*(k:ℝ)-n)*log x
  let c := gapRate n k p a
  let β := sectorShift n k
  let F (s : ℝ) := scoreMean β (L+c*log s) (G s) / s
  have hi := singletonCubic_integrable hkp hpn hx a
  have hF : (∫ y : Gap n → ℝ, F (y a) ∂unitCube (Gap n)) = ∫ s, F s ∂unit := by
    letI : IsProbabilityMeasure unit := ⟨by simp [unit, Real.volume_Ioo]⟩
    exact integral_comp_eval (X := fun _ : Gap n => ℝ) (μ := fun _ => unit)
      (i := a) (single_meas β L c G hG).aestronglyMeasurable
  rw [singleContribution, ladderMeasure, integral_prod_symm _ hi]
  refine congrArg (c * ·) (Eq.trans ?_ hF)
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
    dsimp only [F, scoreMean]
    rw [← integral_div]
    refine integral_congr_ae ((ae_positiveOrthant _).mono fun t ht => ?_)
    simp only [singletonCubic, singleSumLog, sum_log_faceRatio_singleton hkp hpn hx ht y a,
      he t ht, center_shift (hkp.trans hpn), c, L, β, mass]
    ring)

end LadderBox.OrderedGaps
end
