import Four.Weight
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Dvd

/-! Elementary identities for the level-four depth-one and depth-two sums.
All changes of variables are bijections on explicit finite sets of natural indices. -/

namespace Four.Weight
open Finset

private def strand (p i : ℕ) : Finset ℕ :=
  (Ico 1 p).filter fun k => k%4 = i

private def pairSet (p i j : ℕ) : Finset (ℕ × ℕ) :=
  (strand p i ×ˢ strand p j).filter fun ab => ab.1 < ab.2

private lemma memStrand {p i k : ℕ} :
    k ∈ strand p i ↔ 0 < k ∧ k < p ∧ k%4 = i := by
  simp only [strand, mem_filter, mem_Ico]; omega

private lemma memPair {p i j a b : ℕ} :
    (a,b) ∈ pairSet p i j ↔ 0 < a ∧ a < b ∧ b < p ∧ a%4 = i ∧ b%4 = j := by
  simp only [pairSet, mem_filter, mem_product, memStrand]
  omega

variable {K : Type*} [Field K] {p : ℕ} [CharP K p]

private lemma ncast_ne {a : ℕ} (ha : 0 < a) (hb : a < p) : (a : K) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff K p]
  exact Nat.not_dvd_of_pos_of_lt ha hb

private lemma castRev {a : ℕ} (ha : a < p) : ((p-a : ℕ) : K) = -(a:K) := by
  rw [Nat.cast_sub ha.le, CharP.cast_eq_zero K p, zero_sub]

variable (K)

private lemma zstr (p r i : ℕ) : Z K p r i = ∑ a ∈ strand p i, (a:K)⁻¹ ^ r := by
  rw [Z, strand, sum_filter]

private lemma cpair (p : ℕ) (w : ℕ × ℕ → K) (i j : ℕ) :
    colour (triangle p) w i j = ∑ t ∈ pairSet p i j, w t := by
  unfold colour slot
  rw [← sum_filter]
  apply sum_congr _ fun _ _ => rfl
  ext ⟨a,b⟩
  simp only [triangle, mem_filter, mem_product, mem_Ico, memPair]
  omega

theorem ws_reflect (hp4 : p%4 = 3) (r i : ℕ) (_ : 1 ≤ r) (_ : r ≤ 3) (hi : i < 4) :
    Z K p r (3-i) = (-1)^r * Z K p r i := by
  rw [zstr, zstr, mul_sum]
  apply sum_nbij' (fun a => p-a) (fun a => p-a)
  · intro a ha; rw [memStrand] at *; omega
  · intro a ha; rw [memStrand] at *; omega
  · intro a ha; rw [memStrand] at ha; omega
  · intro a ha; rw [memStrand] at ha; omega
  intro a ha
  rw [memStrand] at ha
  rw [castRev ha.2.1, inv_neg, ← mul_pow, neg_one_mul, neg_neg]

theorem ws_yr (hp4 : p%4 = 3) (i j : ℕ) (hi : i < 4) (hj : j < 4) :
    colour (triangle p) (wy K) i j = -colour (triangle p) (wx K) (3-j) (3-i) := by
  rw [cpair, cpair, ← sum_neg_distrib]
  apply sum_nbij' (fun t => (p-t.2,p-t.1)) (fun t => (p-t.2,p-t.1))
  · rintro ⟨a,b⟩ hab; simp only [memPair] at *; omega
  · rintro ⟨a,b⟩ hab; simp only [memPair] at *; omega
  · rintro ⟨a,b⟩ hab; simp only [memPair, Prod.mk.injEq] at *; omega
  · rintro ⟨a,b⟩ hab; simp only [memPair, Prod.mk.injEq] at *; omega
  rintro ⟨a,b⟩ hab
  rw [memPair] at hab
  simp only [wx, wy, castRev hab.2.2.1, castRev (hab.2.1.trans hab.2.2.1), inv_neg]
  ring

private lemma zprod (p i j : ℕ) :
    Z K p 1 i * Z K p 2 j = ∑ t ∈ strand p i ×ˢ strand p j, wx K t := by
  rw [zstr, zstr, sum_mul_sum, sum_product]
  simp only [pow_one, wx]

theorem ws_stuffle (p i j : ℕ) (_ : i < 4) (_ : j < 4) :
    colour (triangle p) (wx K) i j + colour (triangle p) (wy K) j i =
    Z K p 1 i * Z K p 2 j - if i = j then Z K p 3 i else 0 := by
  let B := strand p i ×ˢ strand p j
  have hs : colour (triangle p) (wy K) j i = ∑ t ∈ B with t.2 < t.1, wx K t := by
    rw [cpair]
    apply sum_nbij' Prod.swap Prod.swap
    · rintro ⟨a,b⟩ hab; simp only [B, Prod.swap, memPair, mem_filter, mem_product, memStrand] at *; omega
    · rintro ⟨a,b⟩ hab; simp only [B, Prod.swap, memPair, mem_filter, mem_product, memStrand] at *; omega
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
    · rintro ⟨a,b⟩ _; exact mul_comm _ _
  have hd : (∑ t ∈ B with t.1 = t.2, wx K t) = if i = j then Z K p 3 i else 0 := by
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl, zstr]
      apply sum_nbij' Prod.fst (fun a => (a,a))
      · rintro ⟨a,b⟩ hab; exact (mem_product.mp (mem_filter.mp hab).1).1
      · intro a ha; exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,ha⟩,rfl⟩
      · rintro ⟨a,b⟩ hab; exact Prod.ext rfl (mem_filter.mp hab).2
      · exact fun _ _ => rfl
      · rintro ⟨a,b⟩ hab
        obtain rfl : a = b := (mem_filter.mp hab).2
        simp only [wx, pow_succ' _ 2]
    · rw [if_neg hij]
      apply sum_eq_zero
      rintro ⟨a,b⟩ hab
      simp only [B, mem_filter, mem_product, memStrand] at hab
      omega
  rw [eq_sub_iff_add_eq, hs, ← hd, cpair, zprod]
  change (∑ t ∈ B with t.1 < t.2, wx K t) + _ + _ = _
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨a,b⟩ _
  rcases lt_trichotomy a b with hl|he|hg
  · simp [hl, hl.ne, not_lt.mpr hl.le]
  · simp [he]
  · simp [hg, hg.ne', not_lt.mpr hg.le]

private def firstMap (p : ℕ) (t : ℕ × ℕ) := (t.1,t.1+(p-t.2))

private def secondMap (p : ℕ) (t : ℕ × ℕ) := (p-t.2,t.1+(p-t.2))

omit [CharP K p] in
set_option maxHeartbeats 800000 in
private lemma firstSum (hp4 : p%4 = 3) (i j : ℕ) (hi : i < 4) (hj : j < 4)
    (w : ℕ × ℕ → K) :
    (∑ t ∈ pairSet p i (3-j), w (firstMap p t)) = ∑ t ∈ pairSet p i ((i+j)%4), w t := by
  apply sum_nbij' (firstMap p) (fun t => (t.1,p-(t.2-t.1)))
  · rintro ⟨a,b⟩ hab; simp only [firstMap, memPair] at *; omega
  · rintro ⟨a,b⟩ hab; simp only [memPair] at *; omega
  · rintro ⟨a,b⟩ hab; simp only [firstMap, memPair, Prod.mk.injEq, eq_self, true_and] at *; omega
  · rintro ⟨a,b⟩ hab; simp only [firstMap, memPair, Prod.mk.injEq, eq_self, true_and] at *; omega
  · exact fun _ _ => rfl

omit [CharP K p] in
set_option maxHeartbeats 800000 in
private lemma secondSum (hp4 : p%4 = 3) (i j : ℕ) (hi : i < 4) (hj : j < 4)
    (w : ℕ × ℕ → K) :
    (∑ t ∈ pairSet p i (3-j), w (secondMap p t)) = ∑ t ∈ pairSet p j ((i+j)%4), w t := by
  apply sum_nbij' (secondMap p) (fun t => (t.2-t.1,p-t.1))
  · rintro ⟨a,b⟩ hab; simp only [secondMap, memPair] at *; omega
  · rintro ⟨a,b⟩ hab; simp only [memPair] at *; omega
  · rintro ⟨a,b⟩ hab; simp only [secondMap, memPair, Prod.mk.injEq] at *; omega
  · rintro ⟨a,b⟩ hab; simp only [secondMap, memPair, Prod.mk.injEq] at *; omega
  · exact fun _ _ => rfl

private lemma partialFraction (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : a-b ≠ 0) :
    a⁻¹ * b⁻¹ ^ 2 = a⁻¹ * (a-b)⁻¹ ^ 2 + (-b)⁻¹ * (a-b)⁻¹ ^ 2 + (-b)⁻¹ ^ 2 * (a-b)⁻¹ := by
  rw [inv_neg]
  field_simp
  ring

theorem ws_triangle (hp4 : p%4 = 3) (i j : ℕ) (hi : i < 4) (hj : j < 4) :
    colour (triangle p) (wx K) i (3-j) =
      colour (triangle p) (wx K) i ((i+j)%4) + colour (triangle p) (wx K) j ((i+j)%4) +
      colour (triangle p) (wy K) j ((i+j)%4) := by
  simp only [cpair]
  rw [← firstSum K hp4 i j hi hj (wx K), ← secondSum K hp4 i j hi hj (wx K),
    ← secondSum K hp4 i j hi hj (wy K), ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨a,b⟩ hab
  rw [memPair] at hab
  have h : ((a+(p-b) : ℕ):K) = (a:K)-b := by
    rw [Nat.cast_add, castRev hab.2.2.1, sub_eq_add_neg]
  have hc : (a:K)-b ≠ 0 := by
    rw [← h]
    exact ncast_ne (p := p) (by omega) (by omega)
  simp only [firstMap, secondMap, wx, wy, h, castRev hab.2.2.1]
  exact partialFraction K _ _ (ncast_ne (p := p) (by omega) (by omega))
    (ncast_ne (p := p) (by omega) (by omega)) hc

private def evens (p : ℕ) := (Ico 1 p).filter fun k => k%2 = 0

private def half (p c : ℕ) :=
  (evens p).filter fun k => c*p ≤ 2*k ∧ 2*k < p+c*p

private lemma memEvens {p a : ℕ} : a ∈ evens p ↔ 1 ≤ a ∧ a < p ∧ a%2 = 0 := by
  simp only [evens, mem_filter, mem_Ico, and_assoc]

private lemma memHalf {p c a : ℕ} :
    a ∈ half p c ↔ 1 ≤ a ∧ a < p ∧ a%2 = 0 ∧ c*p ≤ 2*a ∧ 2*a < p+c*p := by
  simp only [half, mem_filter, memEvens, and_assoc]

private lemma dbl_mem {p c a : ℕ} (hp4 : p%4 = 3) (hc : c ≤ 1) (ha : a ∈ half p c) :
    2*a-c*p ∈ strand p c := by
  rw [memHalf] at ha
  rw [memStrand]
  rcases show c = 0 ∨ c = 1 by omega with rfl|rfl <;>
    simp only [Nat.zero_mul, Nat.one_mul] at * <;> omega

private lemma undbl_mem {p c a : ℕ} (hp4 : p%4 = 3) (hc : c ≤ 1) (ha : a ∈ strand p c) :
    (a+c*p)/2 ∈ half p c ∧ 2*((a+c*p)/2)-c*p = a := by
  rw [memStrand] at ha
  rw [memHalf]
  rcases show c = 0 ∨ c = 1 by omega with rfl|rfl <;>
    simp only [Nat.zero_mul, Nat.one_mul] at * <;> omega

private lemma dbl_cast {c a : ℕ} (ha : a ∈ half p c) :
    ((2*a-c*p : ℕ) : K) = 2*(a:K) := by
  rw [Nat.cast_sub (memHalf.mp ha).2.2.2.1, Nat.cast_mul, Nat.cast_mul, CharP.cast_eq_zero K p,
      mul_zero, sub_zero, Nat.cast_two]

private lemma two_ne (hp4 : p%4 = 3) : (2:K) ≠ 0 := by
  exact ncast_ne (K := K) (p := p) (a := 2) (by decide) (by omega)

private lemma dsum (hp4 : p%4 = 3) (r c : ℕ) (hc : c ≤ 1) :
    (∑ a ∈ half p c, (a:K)⁻¹ ^ r) = 2^r * Z K p r c := by
  rw [zstr, mul_sum]
  apply sum_nbij' (fun a => 2*a-c*p) (fun a => (a+c*p)/2)
  · exact fun _ h => dbl_mem hp4 hc h
  · exact fun _ h => (undbl_mem hp4 hc h).1
  · intro a h; rw [memHalf] at h; omega
  · exact fun _ h => (undbl_mem hp4 hc h).2
  intro a h
  rw [dbl_cast K h, ← mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (two_ne K hp4), one_mul]

private lemma sumEven (p r : ℕ) :
    Z K p r 0 + Z K p r 2 = ∑ a ∈ evens p, (a:K)⁻¹ ^ r := by
  have h : evens p = strand p 0 ∪ strand p 2 := by
    ext a; simp only [memEvens, mem_union, memStrand]; omega
  rw [zstr, zstr, h, sum_union]
  apply disjoint_left.mpr
  intro a ha hb; rw [memStrand] at ha hb; omega

theorem ws_halve (hp4 : p%4 = 3) (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ 3) :
    Z K p r 0 + Z K p r 2 = 2^r * (Z K p r 0 + Z K p r 1) := by
  have h : evens p = half p 0 ∪ half p 1 := by
    ext a; simp only [memEvens, mem_union, memHalf, Nat.zero_mul, Nat.one_mul]; omega
  rw [sumEven, h, mul_add, ← dsum K hp4 r 0 (by decide), ← dsum K hp4 r 1 (by decide), sum_union]
  apply disjoint_left.mpr
  intro a ha hb; simp only [memHalf, Nat.zero_mul, Nat.one_mul] at ha hb; omega

theorem ws_total (hp : 7 < p) (hp4 : p%4 = 3) :
    Z K p 2 0 + Z K p 2 1 + Z K p 2 2 + Z K p 2 3 = 0 := by
  have h3 : (3:K) ≠ 0 := ncast_ne (p := p) (a := 3) (by decide) (by omega)
  have a : Z K p 2 2 = Z K p 2 1 := by simpa using ws_reflect K hp4 2 1 (by decide) (by decide) (by decide)
  have b : Z K p 2 3 = Z K p 2 0 := by simpa using ws_reflect K hp4 2 0 (by decide) (by decide) (by decide)
  apply mul_left_cancel₀ h3
  linear_combination -2*ws_halve K hp4 2 (by decide) (by decide) + 5*a + 3*b

private def ePairs (p : ℕ) := (evens p ×ˢ evens p).filter fun t => t.1 < t.2

private def hPairs (p c : ℕ) := (half p c ×ˢ half p c).filter fun t => t.1 < t.2

private lemma sumEPairs (p : ℕ) :
    (∑ t ∈ pairSet p 0 0, wx K t) + (∑ t ∈ pairSet p 0 2, wx K t) +
    (∑ t ∈ pairSet p 2 0, wx K t) + (∑ t ∈ pairSet p 2 2, wx K t) =
    ∑ t ∈ ePairs p, wx K t := by
  have h : ePairs p = pairSet p 0 0 ∪ pairSet p 0 2 ∪ pairSet p 2 0 ∪ pairSet p 2 2 := by
    ext ⟨a,b⟩
    simp only [ePairs, mem_filter, mem_product, memEvens, mem_union, memPair]
    omega
  rw [h, sum_union, sum_union, sum_union]
  all_goals
    apply disjoint_left.mpr
    rintro ⟨a,b⟩ ha hb
    simp only [mem_union, memPair] at ha hb
    omega

private lemma sumHPairs (p : ℕ) :
    (∑ t ∈ ePairs p, wx K t) =
      (∑ t ∈ hPairs p 0, wx K t) + (∑ t ∈ hPairs p 1, wx K t) +
      (∑ t ∈ half p 0 ×ˢ half p 1, wx K t) := by
  have h : ePairs p = hPairs p 0 ∪ hPairs p 1 ∪ (half p 0 ×ˢ half p 1) := by
    ext ⟨a,b⟩
    simp only [ePairs, hPairs, mem_filter, mem_product, memEvens, mem_union, memHalf,
      Nat.zero_mul, Nat.one_mul]
    omega
  rw [h, sum_union, sum_union]
  all_goals
    apply disjoint_left.mpr
    rintro ⟨a,b⟩ ha hb
    simp only [mem_union, hPairs, mem_filter, mem_product, memHalf, Nat.zero_mul, Nat.one_mul]
      at ha hb
    omega

private lemma wxDbl (hp4 : p%4 = 3) {a b c d : ℕ} (ha : a ∈ half p c) (hb : b ∈ half p d) :
    wx K (a,b) = 8 * wx K (2*a-c*p,2*b-d*p) := by
  simp only [wx, dbl_cast K ha, dbl_cast K hb, mul_inv]
  have ht := two_ne K hp4
  field_simp
  ring

private lemma sumSame (hp4 : p%4 = 3) (c : ℕ) (hc : c ≤ 1) :
    (∑ t ∈ hPairs p c, wx K t) = 8 * ∑ t ∈ pairSet p c c, wx K t := by
  rw [mul_sum]
  apply sum_nbij' (fun t => (2*t.1-c*p,2*t.2-c*p)) (fun t => ((t.1+c*p)/2,(t.2+c*p)/2))
  · rintro ⟨a,b⟩ hab
    obtain ⟨⟨ha,hb⟩,h⟩ := (show (a ∈ half p c ∧ b ∈ half p c) ∧ a < b by
      simpa only [hPairs, mem_filter, mem_product] using hab)
    refine mem_filter.mpr ⟨mem_product.mpr ⟨dbl_mem hp4 hc ha, dbl_mem hp4 hc hb⟩, ?_⟩
    change 2*a-c*p < 2*b-c*p
    rw [memHalf] at ha hb
    omega
  · rintro ⟨a,b⟩ hab
    obtain ⟨⟨ha,hb⟩,h⟩ := (show (a ∈ strand p c ∧ b ∈ strand p c) ∧ a < b by
      simpa only [pairSet, mem_filter, mem_product] using hab)
    obtain ⟨ha',ea⟩ := undbl_mem hp4 hc ha
    obtain ⟨hb',eb⟩ := undbl_mem hp4 hc hb
    refine mem_filter.mpr ⟨mem_product.mpr ⟨ha',hb'⟩, ?_⟩
    change (a+c*p)/2 < (b+c*p)/2
    omega
  · rintro ⟨a,b⟩ hab
    simp only [hPairs, mem_filter, mem_product, memHalf, Prod.mk.injEq] at *
    omega
  · rintro ⟨a,b⟩ hab
    simp only [pairSet, mem_filter, mem_product, Prod.mk.injEq] at *
    exact ⟨(undbl_mem hp4 hc hab.1.1).2,(undbl_mem hp4 hc hab.1.2).2⟩
  · rintro ⟨a,b⟩ hab
    simp only [hPairs, mem_filter, mem_product] at hab
    exact wxDbl K hp4 hab.1.1 hab.1.2

private lemma sumMixed (hp4 : p%4 = 3) :
    (∑ t ∈ half p 0 ×ˢ half p 1, wx K t) = 8 * (Z K p 1 0 * Z K p 2 1) := by
  have h : (∑ t ∈ half p 0 ×ˢ half p 1, wx K t) =
      (∑ a ∈ half p 0, (a:K)⁻¹ ^ 1) * (∑ b ∈ half p 1, (b:K)⁻¹ ^ 2) := by
    rw [sum_mul_sum, sum_product]
    simp only [wx, pow_one]
  rw [h, dsum K hp4 _ _ (by decide), dsum K hp4 _ _ (by decide)]
  ring

theorem ws_distribution (hp4 : p%4 = 3) :
    let X := colour (triangle p) (wx K)
    X 0 0 + X 0 2 + X 2 0 + X 2 2 = 8 * (X 0 0 + X 1 1 + Z K p 1 0 * Z K p 2 1) := by
  simp only [cpair]
  rw [sumEPairs, sumHPairs, sumSame K hp4 0 (by decide), sumSame K hp4 1 (by decide),
    sumMixed K hp4, mul_add, mul_add]

/-- Summing all interior binomial coefficients, divided individually by p. -/
private lemma sumCastQuot (p : ℕ) [Fact p.Prime] (hp : 7 < p) :
    (∑ k ∈ Ico 1 p, p.choose k / p) = 2*((2^(p-1)-1)/p) := by
  have hpr := Fact.out (p := p.Prime)
  have h : p * (∑ k ∈ Ico 1 p, p.choose k / p) = 2*(2^(p-1)-1) := by
    rw [mul_sum]
    calc
      _ = ∑ k ∈ Ico 1 p, p.choose k := by
        apply sum_congr rfl
        intro k hk
        rw [mem_Ico] at hk
        exact Nat.mul_div_cancel' (hpr.dvd_choose_self (by omega) hk.2)
      _ = 2*(2^(p-1)-1) := by
        have hs := Nat.sum_range_choose p
        rw [sum_range_succ, ← sum_range_add_sum_Ico _ (show 1 ≤ p by omega), sum_range_one,
          Nat.choose_zero_right, Nat.choose_self] at hs
        have hpw : 2^p = 2*2^(p-1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        omega
  have hd : p ∣ (2^(p-1)-1) := by
    have hd' : p ∣ 2*(2^(p-1)-1) := ⟨_,h.symm⟩
    exact (hpr.dvd_mul.mp hd').resolve_left
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  apply Nat.mul_left_cancel hpr.pos
  rw [h, mul_left_comm p 2, Nat.mul_div_cancel' hd]

variable [Fact p.Prime]

private lemma choosePred (k : ℕ) (hk : k < p) :
    ((p-1).choose k : K) = (-1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpr : p.Prime := Fact.out
    have hd := hpr.dvd_choose_self (Nat.succ_ne_zero _) hk
    have h0 : (p.choose (k+1) : K) = 0 := (CharP.cast_eq_zero_iff K p _).mpr hd
    have hc := Nat.choose_succ_succ (p-1) k
    simp only [Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ p by omega)] at hc
    rw [hc, Nat.cast_add, ih (by omega)] at h0
    rw [pow_succ]
    linear_combination h0

private lemma chooseQuot (k : ℕ) (hk : k ∈ Ico 1 p) :
    ((p.choose k / p : ℕ) : K) = (-1)^(k-1) * (k:K)⁻¹ := by
  rw [mem_Ico] at hk
  have hpr : p.Prime := Fact.out
  have hd := hpr.dvd_choose_self (by omega : k ≠ 0) hk.2
  have hm : p.choose k / p * k = (p-1).choose (k-1) := by
    have h := Nat.succ_mul_choose_eq (p-1) (k-1)
    simp only [Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ p by omega), Nat.sub_add_cancel hk.1] at h
    apply Nat.mul_left_cancel hpr.pos
    rw [← mul_assoc, Nat.mul_div_cancel' hd, h]
  rw [← div_eq_mul_inv]
  apply (eq_div_iff (ncast_ne (K := K) (p := p) hk.1 hk.2)).mpr
  rw [← Nat.cast_mul, hm, choosePred K _ (by omega : k-1 < p)]

omit [Fact p.Prime] in
private lemma harmonic (hp4 : p%4 = 3) :
    (∑ k ∈ Ico 1 p, (k:K)⁻¹) = 0 := by
  have h : (∑ k ∈ Ico 1 p, (k:K)⁻¹) = -(∑ k ∈ Ico 1 p, (k:K)⁻¹) := by
    rw [← sum_neg_distrib]
    apply sum_nbij' (fun k => p-k) (fun k => p-k)
    · intro k hk; rw [mem_Ico] at *; omega
    · intro k hk; rw [mem_Ico] at *; omega
    · intro k hk; rw [mem_Ico] at hk; omega
    · intro k hk; rw [mem_Ico] at hk; omega
    intro k hk
    rw [castRev (mem_Ico.mp hk).2, inv_neg, neg_neg]
  apply mul_left_cancel₀ (two_ne K hp4)
  linear_combination h

/-- The even part of the harmonic sum is minus the Fermat quotient of 2. -/
theorem ws_even (hp : 7 < p) (hp4 : p%4 = 3) :
    Z K p 1 0 + Z K p 1 2 = -(((2^(p-1)-1)/p : ℕ) : K) := by
  have hs := congrArg (fun n : ℕ => (n:K)) (sumCastQuot p hp)
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_two] at hs
  have he : (∑ k ∈ Ico 1 p, ((p.choose k / p : ℕ) : K)) =
      (∑ k ∈ Ico 1 p, (k:K)⁻¹) - 2*(Z K p 1 0 + Z K p 1 2) := by
    rw [sumEven, evens, sum_filter, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k hk
    simp only [chooseQuot K k hk, neg_one_pow_eq_ite, Nat.even_iff, pow_one]
    rw [mem_Ico] at hk
    by_cases h : k%2 = 0
    · rw [if_pos h, if_neg (by omega : ¬ (k-1)%2=0)]
      ring
    · rw [if_neg h, if_pos (by omega : (k-1)%2=0)]
      ring
  rw [he, harmonic K hp4] at hs
  apply mul_left_cancel₀ (two_ne K hp4)
  linear_combination -hs

end Four.Weight
