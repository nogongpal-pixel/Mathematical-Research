import LadderBox.SingletonSource
import LadderBox.SectorIntegral

/-!
# Exact single-gap reduction

Each active gap can affect only the ratio at its own site. The analytic
variables y are arbitrary here, since all identities are polynomial.
-/

namespace LadderBox.OrderedGaps

open Finset

variable {n k p : ℕ} {x : ℝ} {t : Option (Fin n) → ℝ}

theorem singletonCoeff_off (a : Gap n) (h : singletonKind k p a = .off) :
    singletonCoeff k p x t a = 0 := by simp [singletonCoeff, h]

theorem singletonCoeff_weight (hkp : k ≤ p)
    (ht : ∀ i, 0 < t i) (a : Gap n) (ha : singletonKind k p a ≠ .off) :
    bareWeight x t (singletonSource k p a) / bareWeight x t (mainTerm k p a.2) =
    singletonCoeff k p x t a := by
  cases a with
  | mk b v =>
    cases b <;> simp [singletonCoeff, singletonSource, singletonKind, mainTerm] at ha ⊢
    all_goals split_ifs at ha ⊢ <;> first | contradiction | omega | simp [bareWeight]
    all_goals first | exact div_self (ht _).ne' | rw [div_div] | rw [div_div_eq_mul_div, mul_comm]

theorem gapMonomial_at_singleton (y : Gap n → ℝ) (a : Gap n) (D : Finset (Gap n)) :
    gapMonomial y {a} D = (if D = ∅ then 1 else 0) +
      (if D = {a} then y a else 0) :=
  if h : D ⊆ {a} then
    (subset_singleton_iff.mp h).elim (fun he => by simp [he, gapMonomial, (singleton_ne_empty a).symm])
      (fun he => by simp [he, gapMonomial])
  else
    have he : D ≠ ∅ := fun hd => h (hd.symm ▸ empty_subset _)
    have hn : D ≠ {a} := fun hd => h hd.le
    have hz : gapMonomial y {a} D = 0 :=
      (not_subset.mp h).elim fun j hj => prod_eq_zero hj.1 (if_neg hj.2)
    by simp [he, hn, hz]

private theorem singleton_sum (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x)
    (ht : ∀ i, 0 < t i) (y : Gap n → ℝ) (i : Fin n) (a : Gap n) :
    faceRatio k p x (t,y) i {a} = 1 +
      ∑ s ∈ sources i, (if support k p i s = {a} then
        bareWeight x t s / bareWeight x t (mainTerm k p i) * y a else 0) :=
  let w := fun s : Source n => bareWeight x t s / bareWeight x t (mainTerm k p i)
  have h0 : w (mainTerm k p i) = 1 :=
    div_self ((bareWeight_eq hkp hpn hx ht _).trans_ne
      (Sector.weight_pos _ _).ne')
  have hm : support k p i (mainTerm k p i) = ∅ :=
    (support_empty hkp mainTerm_mem).mpr rfl
  have hc : (∑ s ∈ sources i, if support k p i s = ∅ then w s else 0) = 1 :=
    (sum_eq_single_of_mem _ (mainTerm_mem (k := k) (p := p))
      (fun s hs hne => if_neg (mt (support_empty hkp hs).mp hne))).trans
        ((if_pos hm).trans h0)
  by
    simp only [faceRatio, gapMonomial_at_singleton, mul_add, mul_ite, mul_one, mul_zero,
      sum_add_distrib]
    exact congrArg (· + _) hc

/-- Full section 3 singleton table. The coefficient vanishes outside
the X, Y, Z and W cases in `singletonKind`. -/
theorem faceRatio_singleton (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x)
    (ht : ∀ i, 0 < t i) (y : Gap n → ℝ) (i : Fin n) (a : Gap n) :
    faceRatio k p x (t,y) i {a} = 1 +
      (if a.2 = i then y a * singletonCoeff k p x t a else 0) :=
  (singleton_sum hkp hpn hx ht y i a).trans <| congrArg (1 + ·) <|
    if hi : a.2 = i then by
      subst i
      rw [if_pos rfl]
      have hm := singletonSource_mem k p a
      have he : support k p a.2 (singletonSource k p a) = {a} ↔ singletonKind k p a ≠ .off :=
        by simp [support_singleton_iff hkp hpn a hm]
      exact (sum_eq_single_of_mem _ hm (fun _ hs hne => if_neg (fun e =>
        hne ((support_singleton_iff hkp hpn a hs).mp e).2.2))).trans
        (if ha : singletonKind k p a = .off then by
           rw [if_neg (mt he.mp (not_not.mpr ha)), singletonCoeff_off a ha, mul_zero]
         else by rw [if_pos (he.mpr ha), singletonCoeff_weight hkp ht a ha, mul_comm])
    else
      (sum_eq_zero fun _ hs => if_neg (fun he =>
        hi ((support_singleton_iff hkp hpn a hs).mp he).1)).trans (if_neg hi).symm

/-- A singleton contributes at precisely one possible site, with a zero
coefficient for gaps of kind `off`. -/
theorem sum_log_faceRatio_singleton (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x)
    (ht : ∀ i, 0 < t i) (y : Gap n → ℝ) (a : Gap n) :
    (∑ i, Real.log (faceRatio k p x (t,y) i {a})) =
      Real.log (1 + y a * singletonCoeff k p x t a) :=
  (Fintype.sum_eq_single a.2 (fun i hi => by
    rw [faceRatio_singleton hkp hpn hx ht, if_neg (Ne.symm hi), add_zero, Real.log_one])).trans
    (by rw [faceRatio_singleton hkp hpn hx ht, if_pos rfl])

/-- The two gamma variables in a W ratio have distinct indices. -/
theorem previousSite_ne_of_W {a : Gap n} (h : singletonKind k p a = .W) :
    previousSite a.2 ≠ a.2 := by
  simp only [singletonKind] at h
  split_ifs at h
  exact Fin.ne_of_val_ne (by
    simp only [previousSite]
    omega)

theorem singletonCoeff_nonneg (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x)
    (ht : ∀ i, 0 < t i) (a : Gap n) :
    0 ≤ singletonCoeff k p x t a :=
  if ha : singletonKind k p a = .off then (singletonCoeff_off a ha).ge
  else
    have hp : ∀ s, 0 < bareWeight x t s := fun s =>
      (Sector.weight_pos (Sector.ofGamma hkp hpn hx ht) s).trans_eq
        (bareWeight_eq hkp hpn hx ht s).symm
    (div_pos (hp (singletonSource k p a)) (hp (mainTerm k p a.2))).le.trans_eq
      (singletonCoeff_weight hkp ht a ha)

end LadderBox.OrderedGaps
