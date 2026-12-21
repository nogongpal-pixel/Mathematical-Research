import Four.WeightFour
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Reversal and product formulas for normalized residues

The cutoff is strict. Reversal sends a label a to 3−a, and coincident
indices in a product contribute exactly when their labels agree. -/
namespace Four.WeightFour
open Finset

private def strand (p a : ℕ) := (Ico 1 p).filter fun j => rho p j = a

private def pairs (p a b : ℕ) :=
  (strand p a ×ˢ strand p b).filter fun t => t.1 < t.2

private def triples (p a b c : ℕ) :=
  (strand p a ×ˢ pairs p b c).filter fun t => t.1 < t.2.1

variable {p : ℕ} [Fact p.Prime]

private def term (p f j : ℕ) [Fact p.Prime] : ZMod p := (j : ZMod p)⁻¹ ^ f

omit [Fact p.Prime] in
private lemma strand_mem {a j : ℕ} :
    j ∈ strand p a ↔ 1 ≤ j ∧ j < p ∧ rho p j = a := by
  simp only [strand, mem_filter, mem_Ico, and_assoc]

omit [Fact p.Prime] in
private lemma pairs_mem {a b j k : ℕ} :
    (j,k) ∈ pairs p a b ↔ j ∈ strand p a ∧ k ∈ strand p b ∧ j < k := by
  simp only [pairs, mem_filter, mem_product, and_assoc]

omit [Fact p.Prime] in
private lemma triples_mem {a b c j k l : ℕ} :
    (j,k,l) ∈ triples p a b c ↔ j ∈ strand p a ∧ (k,l) ∈ pairs p b c ∧ j < k := by
  simp only [triples, mem_filter, mem_product, and_assoc]

private lemma strand_sum (f a : ℕ) :
    H1 p f a = ∑ j ∈ strand p a, term p f j := by
  simp only [H1, strand, term, one_div, inv_pow]

omit [Fact p.Prime] in
private lemma lower (k b : ℕ) :
    ((Ico (k+1) p).filter fun j => rho p j = b) = (strand p b).filter (k < ·) := by
  ext j; by_cases hj : rho p j = b <;> simp [strand, hj]; omega

private lemma pairs_sum (f g a b : ℕ) :
    H2 p f g a b = ∑ t ∈ pairs p a b, term p f t.1 * term p g t.2 := by
  rw [pairs, sum_filter, sum_product, H2]
  refine sum_congr rfl (fun j _ => ?_)
  rw [lower, sum_filter]
  simp only [one_div, mul_inv, term, inv_pow]

private lemma triples_sum (f g h a b c : ℕ) :
    H3 p f g h a b c = ∑ t ∈ triples p a b c,
      term p f t.1 * (term p g t.2.1 * term p h t.2.2) := by
  rw [triples, sum_filter, sum_product, H3]
  refine sum_congr rfl (fun j _ => ?_)
  rw [lower, sum_filter, pairs, sum_filter, sum_product]
  refine sum_congr rfl (fun k _ => ?_)
  by_cases hlt : j < k
  · rw [if_pos hlt, lower, sum_filter]
    simp only [if_pos hlt, one_div, mul_inv, term, inv_pow, mul_assoc]
  · simp [hlt]

private lemma rho_end (hp : 5 < p) : rho p p = 3 := by
  have ho := (Nat.Prime.eq_two_or_odd (Fact.out : p.Prime)).resolve_left (by omega)
  have hr : (p : ZMod 4) = 1 ∨ (p : ZMod 4) = 3 := by
    rw [show (1 : ZMod 4) = ((1 : ℕ) : ZMod 4) by decide,
      show (3 : ZMod 4) = ((3 : ℕ) : ZMod 4) by decide,
      ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff]
    unfold Nat.ModEq
    omega
  unfold rho
  rcases hr with h|h <;> rw [h] <;> decide

private lemma strand_flip (hp : 5 < p) {a j : ℕ} (ha : a < 4) (hj : j ∈ strand p a) :
    p-j ∈ strand p (3-a) := by
  rw [strand_mem] at hj ⊢
  refine ⟨by omega, by omega, ?_⟩
  rw [rho, Nat.cast_sub hj.2.1.le, mul_sub, ← rho, ← rho,
    rho_end hp, hj.2.2, Nat.cast_sub (show a ≤ 3 by omega)]
  norm_num

private lemma term_flip {j a : ℕ} (hj : j ∈ strand p a) (f : ℕ) :
    (-1)^f * term p f (p-j) = term p f j := by
  rw [term, term, Nat.cast_sub (strand_mem.mp hj).2.1.le, ZMod.natCast_self,
    zero_sub, inv_neg, ← mul_pow, neg_one_mul, neg_neg]

private lemma pairs_flip (hp : 5 < p) {a b j k : ℕ} (ha : a < 4) (hb : b < 4)
    (h : (j,k) ∈ pairs p a b) :
    (p-k,p-j) ∈ pairs p (3-b) (3-a) := by
  rw [pairs_mem] at h ⊢
  refine ⟨strand_flip hp hb h.2.1, strand_flip hp ha h.1, ?_⟩
  have := (strand_mem.mp h.2.1).2.1
  omega

private lemma triples_flip (hp : 5 < p) {a b c j k l : ℕ} (ha : a < 4) (hb : b < 4)
    (hc : c < 4) (h : (j,k,l) ∈ triples p a b c) :
    (p-l,p-k,p-j) ∈ triples p (3-c) (3-b) (3-a) := by
  rw [triples_mem, pairs_mem] at h ⊢
  refine ⟨strand_flip hp hc h.2.1.2.1, ⟨strand_flip hp hb h.2.1.1,
    strand_flip hp ha h.1, ?_⟩, ?_⟩
  · have := (strand_mem.mp h.2.1.1).2.1
    omega
  · have := (strand_mem.mp h.2.1.2.1).2.1
    omega

/-- Reflect the two indices about p/2. -/
theorem reflect2 (hp : 5 < p) (f g a b : ℕ) (ha : a < 4) (hb : b < 4) :
    H2 p f g a b = (-1)^(f+g) * H2 p g f (3-b) (3-a) := by
  rw [pairs_sum, pairs_sum, mul_sum]
  apply sum_nbij' (fun t => (p-t.2,p-t.1)) (fun t => (p-t.2,p-t.1))
  · rintro ⟨j,k⟩ ht
    exact pairs_flip hp ha hb ht
  · rintro ⟨j,k⟩ ht
    simpa only [Nat.sub_sub_self (show a ≤ 3 by omega), Nat.sub_sub_self (show b ≤ 3 by omega)]
      using pairs_flip hp (by omega) (by omega) ht
  · rintro ⟨j,k⟩ ht
    simp only [pairs_mem, strand_mem, Prod.mk.injEq] at ht ⊢
    omega
  · rintro ⟨j,k⟩ ht
    simp only [pairs_mem, strand_mem, Prod.mk.injEq] at ht ⊢
    omega
  · rintro ⟨j,k⟩ ht
    rw [pairs_mem] at ht
    rw [pow_add]
    conv_lhs =>
      rw [← term_flip ht.1 f, ← term_flip ht.2.1 g]
    ac_rfl

/-- Reflect the three indices about p/2. -/
theorem reflect3 (hp : 5 < p) (f g h a b c : ℕ) (ha : a < 4) (hb : b < 4) (hc : c < 4) :
    H3 p f g h a b c = (-1)^(f+g+h) * H3 p h g f (3-c) (3-b) (3-a) := by
  rw [triples_sum, triples_sum, mul_sum]
  apply sum_nbij' (fun t => (p-t.2.2,p-t.2.1,p-t.1)) (fun t => (p-t.2.2,p-t.2.1,p-t.1))
  · rintro ⟨j,k,l⟩ ht
    exact triples_flip hp ha hb hc ht
  · rintro ⟨j,k,l⟩ ht
    simpa only [Nat.sub_sub_self (show a ≤ 3 by omega), Nat.sub_sub_self (show b ≤ 3 by omega),
      Nat.sub_sub_self (show c ≤ 3 by omega)] using triples_flip hp (by omega) (by omega) (by omega) ht
  · rintro ⟨j,k,l⟩ ht
    simp only [triples_mem, pairs_mem, strand_mem, Prod.mk.injEq] at ht ⊢
    omega
  · rintro ⟨j,k,l⟩ ht
    simp only [triples_mem, pairs_mem, strand_mem, Prod.mk.injEq] at ht ⊢
    omega
  · rintro ⟨j,k,l⟩ ht
    rw [triples_mem, pairs_mem] at ht
    rw [pow_add, pow_add]
    conv_lhs =>
      rw [← term_flip ht.1 f, ← term_flip ht.2.1.1 g, ← term_flip ht.2.1.2.1 h]
    ac_rfl

omit [Fact p.Prime] in
private lemma same_label {a b j : ℕ} (ha : a < 4) (hb : b < 4)
    (hj : j ∈ strand p a) (hk : j ∈ strand p b) : a = b := by
  have h : (a : ZMod 4) = b := (strand_mem.mp hj).2.2.symm.trans (strand_mem.mp hk).2.2
  simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using congrArg ZMod.val h

/-- Split the product by the order of two indices. -/
theorem stuffle2 (_hp : 5 < p) (f g a b : ℕ) (ha : a < 4) (hb : b < 4) :
    H1 p f a * H1 p g b = H2 p f g a b + H2 p g f b a +
      (if a = b then H1 p (f+g) a else 0) := by
  let S := strand p a ×ˢ strand p b
  let W := fun t : ℕ × ℕ => term p f t.1 * term p g t.2
  have h₀ : H1 p f a * H1 p g b = ∑ t ∈ S, W t := by
    rw [strand_sum, strand_sum, sum_mul_sum, sum_product]
  have h₁ : H2 p g f b a = ∑ t ∈ S with t.2 < t.1, W t := by
    rw [pairs_sum]
    apply sum_nbij' Prod.swap Prod.swap
    · rintro ⟨j,k⟩ ht
      have h := pairs_mem.mp ht
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h.2.1,h.1⟩,h.2.2⟩
    · rintro ⟨j,k⟩ ht
      have h := mem_product.mp (mem_filter.mp ht).1
      exact pairs_mem.mpr ⟨h.2,h.1,(mem_filter.mp ht).2⟩
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
    · exact fun _ _ => mul_comm _ _
  have h₂ : (∑ t ∈ S with t.1 = t.2, W t) = if a = b then H1 p (f+g) a else 0 := by
    by_cases he : a = b
    · subst b
      rw [if_pos rfl, strand_sum]
      apply sum_nbij' Prod.fst (fun j => (j,j))
      · exact fun _ ht => (mem_product.mp (mem_filter.mp ht).1).1
      · exact fun _ ht => mem_filter.mpr ⟨mem_product.mpr ⟨ht,ht⟩,rfl⟩
      · exact fun _ ht => Prod.ext rfl (mem_filter.mp ht).2
      · exact fun _ _ => rfl
      · rintro ⟨j,k⟩ ht
        obtain rfl : j = k := (mem_filter.mp ht).2
        simp only [W, term, pow_add]
    · rw [if_neg he]
      apply sum_eq_zero
      rintro ⟨j,k⟩ ht
      obtain rfl : j = k := (mem_filter.mp ht).2
      have h := mem_product.mp (mem_filter.mp ht).1
      exact (he (same_label ha hb h.1 h.2)).elim
  rw [h₀, h₁, ← h₂, pairs_sum]
  change _ = (∑ t ∈ S with t.1 < t.2, W t) + _ + _
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨j,k⟩ _
  rcases lt_trichotomy j k with hl|he|hg
  · simp [hl, hl.ne, not_lt.mpr hl.le]
  · simp [he]
  · simp [hg, hg.ne', not_lt.mpr hg.le]

/-- Insert the singleton index into an ordered pair. Two of the five
regions are diagonals, giving the merged weights. -/
theorem stuffle3 (_hp : 5 < p) (f g h a b c : ℕ) (ha : a < 4) (hb : b < 4) (hc : c < 4) :
    H1 p f a * H2 p g h b c = H3 p f g h a b c + H3 p g f h b a c + H3 p g h f b c a +
      (if a = b then H2 p (f+g) h a c else 0) + (if a = c then H2 p g (h+f) b c else 0) := by
  let S := strand p a ×ˢ pairs p b c
  let W := fun t : ℕ × ℕ × ℕ => term p f t.1 * (term p g t.2.1 * term p h t.2.2)
  have h₀ : H1 p f a * H2 p g h b c = ∑ t ∈ S, W t := by
    rw [strand_sum, pairs_sum, sum_mul_sum, sum_product]
  have h₁ : H3 p g f h b a c = ∑ t ∈ S with t.2.1 < t.1 ∧ t.1 < t.2.2, W t := by
    rw [triples_sum]
    apply sum_nbij' (fun t => (t.2.1,t.1,t.2.2)) (fun t => (t.2.1,t.1,t.2.2))
    · rintro ⟨k,j,l⟩ ht
      simp only [triples_mem, pairs_mem] at ht
      exact mem_filter.mpr ⟨mem_product.mpr ⟨ht.2.1.1,pairs_mem.mpr
        ⟨ht.1,ht.2.1.2.1,ht.2.2.trans ht.2.1.2.2⟩⟩,ht.2.2,ht.2.1.2.2⟩
    · rintro ⟨j,k,l⟩ ht
      simp only [S, mem_filter, mem_product, pairs_mem] at ht
      exact triples_mem.mpr ⟨ht.1.2.1, pairs_mem.mpr ⟨ht.1.1,ht.1.2.2.1,ht.2.2⟩,ht.2.1⟩
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
    · exact fun _ _ => mul_left_comm _ _ _
  have h₂ : H3 p g h f b c a = ∑ t ∈ S with t.2.2 < t.1, W t := by
    rw [triples_sum]
    apply sum_nbij' (fun t => (t.2.2,t.1,t.2.1)) (fun t => (t.2.1,t.2.2,t.1))
    · rintro ⟨k,l,j⟩ ht
      simp only [triples_mem, pairs_mem] at ht
      exact mem_filter.mpr ⟨mem_product.mpr ⟨ht.2.1.2.1,pairs_mem.mpr
        ⟨ht.1,ht.2.1.1,ht.2.2⟩⟩,ht.2.1.2.2⟩
    · rintro ⟨j,k,l⟩ ht
      simp only [S, mem_filter, mem_product, pairs_mem] at ht
      exact triples_mem.mpr ⟨ht.1.2.1, pairs_mem.mpr ⟨ht.1.2.2.1,ht.1.1,ht.2⟩,ht.1.2.2.2⟩
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
    · intro t _
      dsimp only [W]
      ac_rfl
  have h₃ : (∑ t ∈ S with t.1 = t.2.1, W t) = if a = b then H2 p (f+g) h a c else 0 := by
    by_cases he : a = b
    · subst b
      rw [if_pos rfl, pairs_sum]
      apply sum_nbij' Prod.snd (fun t => (t.1,t))
      · exact fun _ ht => (mem_product.mp (mem_filter.mp ht).1).2
      · rintro ⟨k,l⟩ ht
        exact mem_filter.mpr ⟨mem_product.mpr ⟨(pairs_mem.mp ht).1,ht⟩,rfl⟩
      · exact fun _ ht => Prod.ext (mem_filter.mp ht).2.symm rfl
      · exact fun _ _ => rfl
      · rintro ⟨j,k,l⟩ ht
        obtain rfl : j = k := (mem_filter.mp ht).2
        simp only [W, term, pow_add, mul_assoc]
    · rw [if_neg he]
      apply sum_eq_zero
      rintro ⟨j,k,l⟩ ht
      obtain rfl : j = k := (mem_filter.mp ht).2
      have ht' := mem_product.mp (mem_filter.mp ht).1
      exact (he (same_label ha hb ht'.1 (pairs_mem.mp ht'.2).1)).elim
  have h₄ : (∑ t ∈ S with t.1 = t.2.2, W t) = if a = c then H2 p g (h+f) b c else 0 := by
    by_cases he : a = c
    · subst c
      rw [if_pos rfl, pairs_sum]
      apply sum_nbij' Prod.snd (fun t => (t.2,t))
      · exact fun _ ht => (mem_product.mp (mem_filter.mp ht).1).2
      · rintro ⟨k,l⟩ ht
        exact mem_filter.mpr ⟨mem_product.mpr ⟨(pairs_mem.mp ht).2.1,ht⟩,rfl⟩
      · exact fun _ ht => Prod.ext (mem_filter.mp ht).2.symm rfl
      · exact fun _ _ => rfl
      · rintro ⟨j,k,l⟩ ht
        obtain rfl : j = l := (mem_filter.mp ht).2
        simp only [W, term, pow_add]
        ac_rfl
    · rw [if_neg he]
      apply sum_eq_zero
      rintro ⟨j,k,l⟩ ht
      obtain rfl : j = l := (mem_filter.mp ht).2
      have ht' := mem_product.mp (mem_filter.mp ht).1
      exact (he (same_label ha hc ht'.1 (pairs_mem.mp ht'.2).2.1)).elim
  rw [h₀, h₁, h₂, ← h₃, ← h₄, triples_sum]
  change _ = (∑ t ∈ S with t.1 < t.2.1, W t) + _ + _ + _ + _
  simp only [sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨j,k,l⟩ ht
  have hkl : k < l := (pairs_mem.mp (mem_product.mp ht).2).2.2
  rcases lt_trichotomy j k with hj|rfl|hk
  · have h' := hj.trans hkl
    simp [hj, not_lt.mpr hj.le, not_lt.mpr h'.le, hj.ne, h'.ne]
  · simp [not_lt.mpr hkl.le, hkl.ne]
  rcases lt_trichotomy j l with hj|rfl|hl
  · simp [hj, not_lt.mpr hj.le, hk, not_lt.mpr hk.le, hj.ne, hk.ne']
  · simp [not_lt.mpr hk.le, hk.ne']
  · simp [hl, not_lt.mpr hl.le, hk, not_lt.mpr hk.le, hl.ne', hk.ne']

end Four.WeightFour
