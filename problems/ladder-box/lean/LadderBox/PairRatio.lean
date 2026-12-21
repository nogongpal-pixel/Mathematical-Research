import LadderBox.SingletonRatio

/-!
# Bilinear two-gap faces and their logarithmic differences
-/

namespace LadderBox.OrderedGaps

open Finset

variable {n k p : ℕ} {x : ℝ} {t : Option (Fin n) → ℝ} {a b : Gap n}

theorem gapMonomial_at_pair (y : Gap n → ℝ) (hab : a ≠ b) (D : Finset (Gap n)) :
    gapMonomial y {a,b} D =
      gapMonomial y {a} D + gapMonomial y {b} D - gapMonomial y ∅ D +
      (if D = {a,b} then y a * y b else 0) :=
  if h : D ⊆ {a,b} then
    have hc : D = ∅ ∨ D = {a} ∨ D = {b} ∨ D = {a,b} :=
      if ha : a ∈ D then
        if hb : b ∈ D then
          Or.inr (Or.inr (Or.inr (Subset.antisymm h
            (insert_subset ha (singleton_subset_iff.mpr hb)))))
        else Or.inr (Or.inl (eq_singleton_iff_unique_mem.mpr
          ⟨ha, fun j hj => (mem_insert.mp (h hj)).resolve_right
            (fun hh => hb ((mem_singleton.mp hh) ▸ hj))⟩))
      else
        have hu : D ⊆ {b} := fun j hj =>
          (mem_insert.mp (h hj)).resolve_left (fun hja => ha (hja ▸ hj))
        (subset_singleton_iff.mp hu).imp_right fun he => Or.inr (Or.inl he)
    have h₀ : (∅ : Finset (Gap n)) ≠ {a,b} := fun he =>
      (show (0 : ℕ) ≠ 2 by decide) ((congrArg card he).trans (card_pair hab))
    have h₁ : ∀ u : Gap n, ({u} : Finset (Gap n)) ≠ {a,b} := fun u he =>
      (show (1 : ℕ) ≠ 2 by decide)
        ((card_singleton u).symm.trans ((congrArg card he).trans (card_pair hab)))
    by rcases hc with rfl | rfl | rfl | rfl <;>
        simp [gapMonomial, hab, Ne.symm hab, h₀, h₁]
  else
    have hz : ∀ J ⊆ ({a,b} : Finset (Gap n)), gapMonomial y J D = 0 :=
      fun J hJ => (not_subset.mp h).elim fun j hj => prod_eq_zero hj.1
        (if_neg fun hm => hj.2 (hJ hm))
    by rw [hz _ (Subset.rfl), hz _ (by simp), hz _ (by simp), hz _ (empty_subset _),
      if_neg (fun he => h he.le), add_zero, sub_zero, add_zero]

noncomputable def pairCoeff (k p : ℕ) (x : ℝ) (t : Option (Fin n) → ℝ)
    (i : Fin n) (a b : Gap n) : ℝ :=
  ∑ s ∈ sources i, if support k p i s = {a,b} then
    bareWeight x t s / bareWeight x t (mainTerm k p i) else 0

theorem faceRatio_pair_linear (k p : ℕ) (x : ℝ) (t : Option (Fin n) → ℝ)
    (y : Gap n → ℝ) (i : Fin n) (hab : a ≠ b) :
    faceRatio k p x (t,y) i {a,b} =
      faceRatio k p x (t,y) i {a} + faceRatio k p x (t,y) i {b} -
      faceRatio k p x (t,y) i ∅ + pairCoeff k p x t i a b * (y a * y b) := by
  simp only [faceRatio, gapMonomial_at_pair y hab, pairCoeff, sum_mul,
    mul_add, mul_sub, mul_ite, ite_mul, mul_zero, zero_mul, sum_add_distrib, sum_sub_distrib]

noncomputable def siteIncrement (k p : ℕ) (x : ℝ) (t : Option (Fin n) → ℝ)
    (y : Gap n → ℝ) (i : Fin n) (a : Gap n) : ℝ :=
  if a.2 = i then y a * singletonCoeff k p x t a else 0

/-- The four coefficients on the a,b face. -/
theorem faceRatio_pair (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x)
    (ht : ∀ i, 0 < t i) (y : Gap n → ℝ) (i : Fin n) (hab : a ≠ b) :
    faceRatio k p x (t,y) i {a,b} =
      1 + siteIncrement k p x t y i a + siteIncrement k p x t y i b +
      pairCoeff k p x t i a b * (y a * y b) :=
  have h0 : faceRatio k p x (t,y) i ∅ = 1 :=
    (faceRatio_eq hkp hpn hx (w := (t,y)) ht i ∅).trans (GapPolynomial.eval_empty _ _)
  by
    rw [faceRatio_pair_linear k p x t y i hab, h0,
      faceRatio_singleton hkp hpn hx ht y i a, faceRatio_singleton hkp hpn hx ht y i b,
      siteIncrement, siteIncrement]
    ring

end LadderBox.OrderedGaps
