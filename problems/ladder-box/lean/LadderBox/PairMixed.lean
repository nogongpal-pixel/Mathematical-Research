import LadderBox.PairLocations
import LadderBox.PairRatio
import LadderBox.PairDerivative

/-! # Exhaustive support restriction for mixed differences -/

namespace LadderBox.OrderedGaps
open Finset MeasureTheory
variable {n k p : ℕ} {i : Fin n} {a b : Gap n} {x : ℝ}

/-- The site conditions for simultaneous nonzero singletons
in rows F3, F5, F9 and F10. -/
def crossSite (k p : ℕ) (i : Fin n) : Prop :=
  (i.val + 1 = k ∧ k = p) ∨
  (i.val = k ∧ k + 1 = p) ∨
  (k < i.val ∧ i.val + 1 = p) ∨
  (i.val = p ∧ k = p)

theorem crossSite_iff (hkp : k ≤ p) :
    singletonKind k p (false,i) ≠ .off ∧ singletonKind k p (true,i) ≠ .off ↔
      crossSite k p i := by
  simp [singletonKind, crossSite]
  split_ifs <;> simp <;> omega

/-- Either a genuine degree-two monomial, or two singleton monomials
in the same polynomial, are required for the mixed difference to survive. -/
def pairActive (k p : ℕ) (i : Fin n) (a b : Gap n) : Prop :=
  (∃ s ∈ sources i, pairSource k p i s ∧ sourcePair k p i s = {a,b}) ∨
  (crossSite k p i ∧ crossPair i = {a,b})

theorem cross_of_increments (hkp : k ≤ p) {t : Option (Fin n) → ℝ} {y : Gap n → ℝ}
    (hab : a ≠ b) (ha : siteIncrement k p x t y i a ≠ 0)
    (hb : siteIncrement k p x t y i b ≠ 0) :
    crossSite k p i ∧ crossPair i = {a,b} := by
  have he : ∀ c, siteIncrement k p x t y i c ≠ 0 →
      c.2 = i ∧ singletonKind k p c ≠ .off := by
    intro c hc
    constructor
    · by_contra hn
      exact hc (if_neg hn)
    · intro ho
      exact hc (by simp [siteIncrement, singletonCoeff, ho])
  rcases a with ⟨u, j⟩
  rcases b with ⟨v, l⟩
  obtain ⟨hj, hu⟩ := he _ ha
  obtain ⟨hl, hv⟩ := he _ hb
  change j = i at hj
  change l = i at hl
  subst j
  subst l
  cases u <;> cases v
  · exact (hab rfl).elim
  · exact ⟨(crossSite_iff hkp).mp ⟨hu,hv⟩, rfl⟩
  · exact ⟨(crossSite_iff hkp).mp ⟨hv,hu⟩, pair_comm _ _⟩
  · exact (hab rfl).elim

theorem mixed_vanish (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x)
    {t : Option (Fin n) → ℝ} (ht : ∀ j, 0 < t j) (y : Gap n → ℝ) (hab : a ≠ b)
    (h : ¬ pairActive k p i a b) :
    Real.log (faceRatio k p x (t,y) i {a,b}) -
      Real.log (faceRatio k p x (t,y) i {a}) -
      Real.log (faceRatio k p x (t,y) i {b}) = 0 := by
  have hc : pairCoeff k p x t i a b = 0 := by
    refine sum_eq_zero fun s hs => if_neg fun he => ?_
    have hsource := (support_card_two_iff hkp hpn hs).mp
      ((congrArg card he).trans (card_pair hab))
    exact h (.inl ⟨s, hs, hsource, (support_eq_sourcePair hkp hpn hsource).symm.trans he⟩)
  rw [faceRatio_pair hkp hpn hx ht y i hab, hc,
    faceRatio_singleton hkp hpn hx ht y i a, faceRatio_singleton hkp hpn hx ht y i b]
  unfold siteIncrement
  by_cases ha : siteIncrement k p x t y i a = 0
  · unfold siteIncrement at ha
    simp [ha]
  · have hb : siteIncrement k p x t y i b = 0 :=
      Classical.byContradiction fun hb => h (.inr (cross_of_increments hkp hab ha hb))
    unfold siteIncrement at hb
    simp [hb]

/-- The interaction integral is zero outside the classified rows. -/
theorem pairContribution_zero (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x) (hab : a ≠ b)
    (h : ∀ i, ¬ pairActive k p i a b) : pairContribution n k p x a b = 0 := by
  have he : pairLog k p x a b =ᵐ[ladderMeasure (Option (Fin n)) (Gap n)] (fun _ => 0) := by
    refine (ae_ladderMeasure _ _).mono fun w hw => ?_
    simp only [pairLog, sumLog, ← sum_sub_distrib]
    rw [sum_eq_zero (fun i _ => mixed_vanish hkp hpn hx hw.1 w.2 hab (h i)), mul_zero]
  rw [pairContribution, integral_congr_ae he, integral_zero, mul_zero]

end LadderBox.OrderedGaps
