import Four.WeightFour
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp

/-! # Partial fractions on the two ordered domains -/

namespace Four.WeightFour
open Finset
variable {p : ℕ} [Fact p.Prime]

private abbrev I2 := Σ _ : ℕ, ℕ
private abbrev I3 := Σ _ : ℕ, I2

private def pairs (p a b : ℕ) : Finset I2 :=
  ((Ico 1 p).filter (fun j => rho p j = a)).sigma
    (fun j => (Ico (j+1) p).filter (fun k => rho p k = b))

private def triples (p a b c : ℕ) : Finset I3 :=
  ((Ico 1 p).filter (fun j => rho p j = a)).sigma
    (fun j => ((Ico (j+1) p).filter (fun k => rho p k = b)).sigma
      (fun k => (Ico (k+1) p).filter (fun l => rho p l = c)))

private def frac2 (f g : ℕ) (t : I2) : ZMod p :=
  1 / ((t.1 : ZMod p)^f * (t.2 : ZMod p)^g)

private def frac3 (f g h : ℕ) (t : I3) : ZMod p :=
  1 / ((t.1 : ZMod p)^f * (t.2.1 : ZMod p)^g * (t.2.2 : ZMod p)^h)

private theorem H2_pairs (f g a b : ℕ) :
    H2 p f g a b = ∑ t ∈ pairs p a b, frac2 f g t := by
  simp only [pairs, sum_sigma, frac2, H2]

private theorem H3_triples (f g h a b c : ℕ) :
    H3 p f g h a b c = ∑ t ∈ triples p a b c, frac3 f g h t := by
  simp only [triples, sum_sigma, frac3, H3]

private lemma memPairs {p a b i j : ℕ} :
    ⟨i,j⟩ ∈ pairs p a b ↔
    0 < i ∧ i < j ∧ j < p ∧ rho p i = a ∧ rho p j = b := by
  simp only [pairs, mem_sigma, mem_filter, mem_Ico]
  constructor
  · rintro ⟨⟨⟨h,_⟩,ha⟩,⟨i,j⟩,hb⟩
    exact ⟨h,i,j,ha,hb⟩
  · rintro ⟨h,i,j,ha,hb⟩
    exact ⟨⟨⟨h,lt_trans i j⟩,ha⟩,⟨i,j⟩,hb⟩

private lemma memTriples {p a b c i j k : ℕ} :
    ⟨i,j,k⟩ ∈ triples p a b c ↔
    0 < i ∧ i < j ∧ j < k ∧ k < p ∧ rho p i = a ∧ rho p j = b ∧ rho p k = c := by
  simp only [triples, mem_sigma, mem_filter, mem_Ico]
  constructor
  · rintro ⟨⟨⟨h,_⟩,ha⟩,⟨⟨i,_⟩,hb⟩,⟨j,k⟩,hc⟩
    exact ⟨h,i,j,k,ha,hb,hc⟩
  · rintro ⟨h,i,j,k,ha,hb,hc⟩
    exact ⟨⟨⟨h,lt_trans i (lt_trans j k)⟩,ha⟩,⟨⟨i,lt_trans j k⟩,hb⟩,⟨j,k⟩,hc⟩

private def cone2 (p a b : ℕ) : Finset I2 :=
  ((Ico 1 p).filter (fun j => rho p j = a)).sigma
    (fun j => (Ico 1 (p-j)).filter (fun k => rho p k = b))

private def cone3 (p a b c : ℕ) : Finset I3 :=
  ((Ico 1 p).filter (fun j => rho p j = a)).sigma
    (fun j => ((Ico 1 (p-j)).filter (fun l => rho p l = b)).sigma
      (fun l => (Ico (l+1) (p-j)).filter (fun k => rho p k = c)))

private lemma memCone2 {p a b j k : ℕ} :
    ⟨j,k⟩ ∈ cone2 p a b ↔
    0 < j ∧ 0 < k ∧ j + k < p ∧ rho p j = a ∧ rho p k = b := by
  simp only [cone2, mem_sigma, mem_filter, mem_Ico]
  constructor
  · rintro ⟨⟨⟨h,_⟩,ha⟩,⟨i,j⟩,hb⟩
    exact ⟨h,i,by omega,ha,hb⟩
  · rintro ⟨h,i,j,ha,hb⟩
    exact ⟨⟨⟨h,by omega⟩,ha⟩,⟨i,by omega⟩,hb⟩

private lemma memCone3 {p a b c j l k : ℕ} :
    ⟨j,l,k⟩ ∈ cone3 p a b c ↔
    0 < j ∧ 0 < l ∧ l < k ∧ j + k < p ∧
      rho p j = a ∧ rho p l = b ∧ rho p k = c := by
  simp only [cone3, mem_sigma, mem_filter, mem_Ico]
  constructor
  · rintro ⟨⟨⟨h,_⟩,ha⟩,⟨⟨i,_⟩,hb⟩,⟨j,k⟩,hc⟩
    exact ⟨h,i,j,by omega,ha,hb,hc⟩
  · rintro ⟨h,i,j,k,ha,hb,hc⟩
    exact ⟨⟨⟨h,by omega⟩,ha⟩,⟨⟨i,by omega⟩,hb⟩,⟨j,by omega⟩,hc⟩

private lemma rho_self (hp : 5 < p) : rho p p = 3 := by
  have h := (Fact.out : p.Prime).mod_two_eq_one_iff_ne_two.mpr (show p ≠ 2 by omega)
  unfold rho
  rw [← ZMod.natCast_mod p 4]
  rcases (show p%4 = 1 ∨ p%4 = 3 by omega) with h4|h4 <;> rw [h4] <;> decide

private lemma rho_add (p i j : ℕ) : rho p (i+j) = rho p i + rho p j := by
  simp only [rho, Nat.cast_add, mul_add]

private lemma rho_sub (p : ℕ) {i j : ℕ} (h : j ≤ i) :
    rho p (i-j) = rho p i - rho p j := by
  simp only [rho, Nat.cast_sub h, mul_sub]

private lemma ext2 {i j r s : ℕ} (h : i=r) (g : j=s) :
    (⟨i,j⟩ : I2) = ⟨r,s⟩ := by rw [h,g]

private lemma ext3 {i j k r s t : ℕ} (h : i=r) (g : j=s) (f : k=t) :
    (⟨i,j,k⟩ : I3) = ⟨r,s,t⟩ := by rw [h,g,f]

private theorem base2 (hp : 5 < p) (f g a b : ℕ) (hb : b < 4) :
    H2 p f g a (3-b) = ∑ t ∈ cone2 p a b, frac2 f g ⟨t.1,p-t.2⟩ := by
  rw [H2_pairs]
  symm
  apply sum_nbij' (fun t => ⟨t.1,p-t.2⟩) (fun t => ⟨t.1,p-t.2⟩)
  · rintro ⟨j,k⟩ h
    rw [memCone2] at h
    simp only [memPairs]
    refine ⟨h.1, by omega, by omega, h.2.2.2.1, ?_⟩
    rw [rho_sub p (by omega : k ≤ p), rho_self hp, h.2.2.2.2,
      Nat.cast_sub (show b ≤ 3 by omega), Nat.cast_ofNat]
  · rintro ⟨j,k⟩ h
    rw [memPairs] at h
    simp only [memCone2]
    refine ⟨h.1, by omega, by omega, h.2.2.2.1, ?_⟩
    rw [rho_sub p (by omega : k ≤ p), rho_self hp, h.2.2.2.2,
      Nat.cast_sub (show b ≤ 3 by omega), Nat.cast_ofNat, sub_sub_cancel]
  · rintro ⟨j,k⟩ h
    rw [memCone2] at h
    exact ext2 rfl (by dsimp only; omega)
  · rintro ⟨j,k⟩ h
    rw [memPairs] at h
    exact ext2 rfl (by dsimp only; omega)
  · exact fun _ _ => rfl

private theorem left2 (f g a b : ℕ) :
    H2 p f g a ((a+b)%4) = ∑ t ∈ cone2 p a b, frac2 f g ⟨t.1,t.1+t.2⟩ := by
  rw [H2_pairs]
  symm
  apply sum_nbij' (fun t => ⟨t.1,t.1+t.2⟩) (fun t => ⟨t.1,t.2-t.1⟩)
  · rintro ⟨j,k⟩ h
    rw [memCone2] at h
    simp only [memPairs, rho_add, h.2.2.2.1, h.2.2.2.2, ZMod.natCast_mod, Nat.cast_add]
    exact ⟨h.1,by omega,h.2.2.1,trivial,trivial⟩
  · rintro ⟨j,k⟩ h
    rw [memPairs] at h
    simp only [memCone2, rho_sub p h.2.1.le, h.2.2.2.1, h.2.2.2.2,
      ZMod.natCast_mod, Nat.cast_add, add_sub_cancel_left]
    exact ⟨h.1,by omega,by omega,trivial,trivial⟩
  · rintro ⟨j,k⟩ _
    exact ext2 rfl (Nat.add_sub_cancel_left j k)
  · rintro ⟨j,k⟩ h
    rw [memPairs] at h
    exact ext2 rfl (Nat.add_sub_of_le h.2.1.le)
  · exact fun _ _ => rfl

private theorem right2 (f g a b : ℕ) :
    H2 p f g b ((a+b)%4) = ∑ t ∈ cone2 p a b, frac2 f g ⟨t.2,t.1+t.2⟩ := by
  rw [H2_pairs]
  symm
  apply sum_nbij' (fun t => ⟨t.2,t.1+t.2⟩) (fun t => ⟨t.2-t.1,t.1⟩)
  · rintro ⟨j,k⟩ h
    rw [memCone2] at h
    simp only [memPairs, rho_add, h.2.2.2.1, h.2.2.2.2, ZMod.natCast_mod, Nat.cast_add]
    exact ⟨h.2.1,by omega,h.2.2.1,trivial,trivial⟩
  · rintro ⟨j,k⟩ h
    rw [memPairs] at h
    simp only [memCone2, rho_sub p h.2.1.le, h.2.2.2.1, h.2.2.2.2,
      ZMod.natCast_mod, Nat.cast_add, add_sub_cancel_right]
    exact ⟨by omega,h.1,by omega,trivial,trivial⟩
  · rintro ⟨j,k⟩ _
    exact ext2 (Nat.add_sub_cancel j k) rfl
  · rintro ⟨j,k⟩ h
    rw [memPairs] at h
    exact ext2 rfl (Nat.sub_add_cancel h.2.1.le)
  · exact fun _ _ => rfl

private theorem nz {m : ℕ} (hm : 0 < m) (h : m < p) : (m : ZMod p) ≠ 0 :=
  mt (ZMod.natCast_eq_zero_iff m p).mp (Nat.not_dvd_of_pos_of_lt hm h)

private theorem twoNZ {a b j k : ℕ} (h : ⟨j,k⟩ ∈ cone2 p a b) :
    ((p-k:ℕ):ZMod p) = -(k:ZMod p) ∧ (j:ZMod p) ≠ 0 ∧ (k:ZMod p) ≠ 0 ∧
      (j:ZMod p) + k ≠ 0 := by
  rw [memCone2] at h
  refine ⟨?_, nz h.1 (by omega), nz h.2.1 (by omega), ?_⟩
  · rw [Nat.cast_sub (show k ≤ p by omega), ZMod.natCast_self, zero_sub]
  · rw [← Nat.cast_add]
    exact nz (by omega) h.2.2.1

theorem triangle_11 (hp : 5 < p) (a b : ℕ) (_ha : a < 4) (hb : b < 4) :
    -H2 p 1 1 a (3-b) = H2 p 1 1 a ((a+b)%4) + H2 p 1 1 b ((a+b)%4) := by
  rw [base2 hp _ _ _ _ hb, left2 1 1 a b, right2 1 1 a b, ← sum_neg_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨j,k⟩ h
  obtain ⟨he,hj,hk,hs⟩ := twoNZ h
  simp only [frac2, Nat.cast_add, he]
  field_simp
  ring

theorem triangle_12 (hp : 5 < p) (a b : ℕ) (_ha : a < 4) (hb : b < 4) :
    H2 p 1 2 a (3-b) =
      H2 p 1 2 a ((a+b)%4) +
      H2 p 1 2 b ((a+b)%4) +
      H2 p 2 1 b ((a+b)%4) := by
  rw [base2 hp _ _ _ _ hb,
    left2 1 2 a b,
    right2 1 2 a b,
    right2 2 1 a b]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨j,k⟩ h
  obtain ⟨he,hj,hk,hs⟩ := twoNZ h
  simp only [frac2, Nat.cast_add, he]
  field_simp
  ring

theorem triangle_21 (hp : 5 < p) (a b : ℕ) (_ha : a < 4) (hb : b < 4) :
    -H2 p 2 1 a (3-b) =
      H2 p 1 2 a ((a+b)%4) +
      H2 p 2 1 a ((a+b)%4) +
      H2 p 1 2 b ((a+b)%4) := by
  rw [base2 hp _ _ _ _ hb,
    left2 1 2 a b,
    left2 2 1 a b,
    right2 1 2 a b]
  simp only [← sum_add_distrib, ← sum_neg_distrib]
  apply sum_congr rfl
  rintro ⟨j,k⟩ h
  obtain ⟨he,hj,hk,hs⟩ := twoNZ h
  simp only [frac2, Nat.cast_add, he]
  field_simp
  ring

theorem triangle_13 (hp : 5 < p) (a b : ℕ) (_ha : a < 4) (hb : b < 4) :
    -H2 p 1 3 a (3-b) =
      H2 p 1 3 a ((a+b)%4) +
      H2 p 1 3 b ((a+b)%4) +
      H2 p 2 2 b ((a+b)%4) +
      H2 p 3 1 b ((a+b)%4) := by
  rw [base2 hp _ _ _ _ hb,
    left2 1 3 a b,
    right2 1 3 a b,
    right2 2 2 a b,
    right2 3 1 a b]
  simp only [← sum_add_distrib, ← sum_neg_distrib]
  apply sum_congr rfl
  rintro ⟨j,k⟩ h
  obtain ⟨he,hj,hk,hs⟩ := twoNZ h
  simp only [frac2, Nat.cast_add, he]
  field_simp
  ring

theorem triangle_22 (hp : 5 < p) (a b : ℕ) (_ha : a < 4) (hb : b < 4) :
    H2 p 2 2 a (3-b) =
      2 * H2 p 1 3 a ((a+b)%4) +
      H2 p 2 2 a ((a+b)%4) +
      2 * H2 p 1 3 b ((a+b)%4) +
      H2 p 2 2 b ((a+b)%4) := by
  rw [base2 hp _ _ _ _ hb,
    left2 1 3 a b,
    left2 2 2 a b,
    right2 1 3 a b,
    right2 2 2 a b]
  simp only [← sum_add_distrib, two_mul]
  apply sum_congr rfl
  rintro ⟨j,k⟩ h
  obtain ⟨he,hj,hk,hs⟩ := twoNZ h
  simp only [frac2, Nat.cast_add, he]
  field_simp
  ring

theorem triangle_31 (hp : 5 < p) (a b : ℕ) (_ha : a < 4) (hb : b < 4) :
    -H2 p 3 1 a (3-b) =
      H2 p 1 3 a ((a+b)%4) +
      H2 p 2 2 a ((a+b)%4) +
      H2 p 3 1 a ((a+b)%4) +
      H2 p 1 3 b ((a+b)%4) := by
  rw [base2 hp _ _ _ _ hb,
    left2 1 3 a b,
    left2 2 2 a b,
    left2 3 1 a b,
    right2 1 3 a b]
  simp only [← sum_add_distrib, ← sum_neg_distrib]
  apply sum_congr rfl
  rintro ⟨j,k⟩ h
  obtain ⟨he,hj,hk,hs⟩ := twoNZ h
  simp only [frac2, Nat.cast_add, he]
  field_simp
  ring

/-- The substitution j ↦ p−j carries ℓ < k < p−j to the ordered triple. -/
private theorem base3 (hp : 5 < p) (f g h a b c : ℕ) (ha : a < 4) :
    H3 p f g h b c (3-a) =
    ∑ t ∈ cone3 p a b c, frac3 f g h ⟨t.2.1,t.2.2,p-t.1⟩ := by
  rw [H3_triples]
  symm
  apply sum_nbij' (fun t => ⟨t.2.1,t.2.2,p-t.1⟩) (fun t => ⟨p-t.2.2,t.1,t.2.1⟩)
  · rintro ⟨j,l,k⟩ ht
    rw [memCone3] at ht
    simp only [memTriples]
    refine ⟨ht.2.1,ht.2.2.1,by omega,by omega,ht.2.2.2.2.2.1,ht.2.2.2.2.2.2,?_⟩
    rw [rho_sub p (by omega : j ≤ p), rho_self hp, ht.2.2.2.2.1,
      Nat.cast_sub (show a ≤ 3 by omega), Nat.cast_ofNat]
  · rintro ⟨x,y,z⟩ ht
    rw [memTriples] at ht
    simp only [memCone3]
    refine ⟨by omega, ht.1, ht.2.1, by omega, ?_, ht.2.2.2.2.1, ht.2.2.2.2.2.1⟩
    rw [rho_sub p (by omega : z ≤ p), rho_self hp, ht.2.2.2.2.2.2,
      Nat.cast_sub (show a ≤ 3 by omega), Nat.cast_ofNat, sub_sub_cancel]
  · rintro ⟨j,l,k⟩ ht
    rw [memCone3] at ht
    exact ext3 (by dsimp only; omega) rfl rfl
  · rintro ⟨x,y,z⟩ ht
    rw [memTriples] at ht
    exact ext3 rfl rfl (by dsimp only; omega)
  · exact fun _ _ => rfl

private theorem last3 (f g h a b c : ℕ) :
    H3 p f g h b c ((a+c)%4) =
    ∑ t ∈ cone3 p a b c, frac3 f g h ⟨t.2.1,t.2.2,t.1+t.2.2⟩ := by
  rw [H3_triples]
  symm
  apply sum_nbij' (fun t => ⟨t.2.1,t.2.2,t.1+t.2.2⟩) (fun t => ⟨t.2.2-t.2.1,t.1,t.2.1⟩)
  · rintro ⟨j,l,k⟩ ht
    rw [memCone3] at ht
    obtain ⟨hj,hl,hk,hm,ra,rb,rc⟩ := ht
    simp only [memTriples, rho_add, ra, rb, rc, ZMod.natCast_mod, Nat.cast_add]
    exact ⟨hl,hk,by omega,hm,trivial,trivial,trivial⟩
  · rintro ⟨x,y,z⟩ ht
    rw [memTriples] at ht
    obtain ⟨hx,hy,hz,hm,rb,rc,rac⟩ := ht
    simp only [memCone3, rho_sub p hz.le, rb, rc, rac,
      ZMod.natCast_mod, Nat.cast_add, add_sub_cancel_right]
    exact ⟨by omega,hx,hy,by omega,trivial,trivial,trivial⟩
  · rintro ⟨j,l,k⟩ _
    exact ext3 (Nat.add_sub_cancel j k) rfl rfl
  · rintro ⟨x,y,z⟩ ht
    rw [memTriples] at ht
    exact ext3 rfl rfl (Nat.sub_add_cancel ht.2.2.1.le)
  · exact fun _ _ => rfl

private theorem left3 (f g h a b c : ℕ) :
    H3 p f g h a ((a+b)%4) ((a+c)%4) =
    ∑ t ∈ cone3 p a b c, frac3 f g h ⟨t.1,t.1+t.2.1,t.1+t.2.2⟩ := by
  rw [H3_triples]
  symm
  apply sum_nbij' (fun t => ⟨t.1,t.1+t.2.1,t.1+t.2.2⟩) (fun t => ⟨t.1,t.2.1-t.1,t.2.2-t.1⟩)
  · rintro ⟨j,l,k⟩ ht
    rw [memCone3] at ht
    obtain ⟨hj,hl,hk,hm,ra,rb,rc⟩ := ht
    simp only [memTriples, rho_add, ra, rb, rc, ZMod.natCast_mod, Nat.cast_add]
    exact ⟨hj,by omega,by omega,hm,trivial,trivial,trivial⟩
  · rintro ⟨x,y,z⟩ ht
    rw [memTriples] at ht
    obtain ⟨hx,hy,hz,hm,ra,rab,rac⟩ := ht
    simp only [memCone3, rho_sub p hy.le, rho_sub p (hy.trans hz).le, ra, rab, rac,
      ZMod.natCast_mod, Nat.cast_add, add_sub_cancel_left]
    exact ⟨hx,by omega,by omega,by omega,trivial,trivial,trivial⟩
  · rintro ⟨j,l,k⟩ _
    exact ext3 rfl (Nat.add_sub_cancel_left j l) (Nat.add_sub_cancel_left j k)
  · rintro ⟨x,y,z⟩ ht
    rw [memTriples] at ht
    exact ext3 rfl (Nat.add_sub_of_le ht.2.1.le)
      (Nat.add_sub_of_le (ht.2.1.trans ht.2.2.1).le)
  · exact fun _ _ => rfl

private theorem right3 (f g h a b c : ℕ) :
    H3 p f g h b ((a+b)%4) ((a+c)%4) =
    ∑ t ∈ cone3 p a b c, frac3 f g h ⟨t.2.1,t.1+t.2.1,t.1+t.2.2⟩ := by
  rw [H3_triples]
  symm
  apply sum_nbij' (fun t => ⟨t.2.1,t.1+t.2.1,t.1+t.2.2⟩)
    (fun t => ⟨t.2.1-t.1,t.1,t.2.2-(t.2.1-t.1)⟩)
  · rintro ⟨j,l,k⟩ ht
    rw [memCone3] at ht
    obtain ⟨hj,hl,hk,hm,ra,rb,rc⟩ := ht
    simp only [memTriples, rho_add, ra, rb, rc, ZMod.natCast_mod, Nat.cast_add]
    exact ⟨hl,by omega,by omega,hm,trivial,trivial,trivial⟩
  · rintro ⟨x,y,z⟩ ht
    rw [memTriples] at ht
    obtain ⟨hx,hy,hz,hm,rb,rab,rac⟩ := ht
    simp only [memCone3, rho_sub p hy.le, rho_sub p (show y-x ≤ z by omega), rb, rab, rac,
      ZMod.natCast_mod, Nat.cast_add, add_sub_cancel_right, add_sub_cancel_left]
    exact ⟨by omega,hx,by omega,by omega,trivial,trivial,trivial⟩
  · rintro ⟨j,l,k⟩ _
    exact ext3 (Nat.add_sub_cancel j l) rfl (by dsimp only; omega)
  · rintro ⟨x,y,z⟩ ht
    rw [memTriples] at ht
    exact ext3 rfl (Nat.sub_add_cancel ht.2.1.le) (by dsimp only; omega)
  · exact fun _ _ => rfl

private theorem threeNZ {a b c j l k : ℕ} (h : ⟨j,l,k⟩ ∈ cone3 p a b c) :
    ((p-j:ℕ):ZMod p) = -(j:ZMod p) ∧ (j:ZMod p) ≠ 0 ∧ (l:ZMod p) ≠ 0 ∧
      (k:ZMod p) ≠ 0 ∧ (j:ZMod p) + l ≠ 0 ∧ (j:ZMod p) + k ≠ 0 := by
  rw [memCone3] at h
  refine ⟨?_, nz h.1 (by omega), nz h.2.1 (by omega), nz (by omega) (by omega), ?_, ?_⟩
  · rw [Nat.cast_sub (show j ≤ p by omega), ZMod.natCast_self, zero_sub]
  · rw [← Nat.cast_add]
    exact nz (by omega) (by omega)
  · rw [← Nat.cast_add]
    exact nz (by omega) (by omega)

theorem triangle_111 (hp : 5 < p) (a b c : ℕ) (ha : a < 4) (_hb : b < 4) (_hc : c < 4) :
    -H3 p 1 1 1 b c (3-a) =
      H3 p 1 1 1 b c ((a+c)%4) +
      H3 p 1 1 1 a ((a+b)%4) ((a+c)%4) +
      H3 p 1 1 1 b ((a+b)%4) ((a+c)%4) := by
  rw [base3 hp _ _ _ _ _ _ ha,
    last3 1 1 1 a b c,
    left3 1 1 1 a b c,
    right3 1 1 1 a b c]
  simp only [← sum_add_distrib, ← sum_neg_distrib]
  apply sum_congr rfl
  rintro ⟨j,l,k⟩ ht
  obtain ⟨he,hj,hl,hk,hjl,hjk⟩ := threeNZ ht
  simp only [frac3, Nat.cast_add, he]
  field_simp
  ring

theorem triangle_112 (hp : 5 < p) (a b c : ℕ) (ha : a < 4) (_hb : b < 4) (_hc : c < 4) :
    -H3 p 1 2 1 b c (3-a) =
      H3 p 1 1 2 b c ((a+c)%4) +
      H3 p 1 2 1 b c ((a+c)%4) +
      H3 p 1 1 2 a ((a+b)%4) ((a+c)%4) +
      H3 p 1 1 2 b ((a+b)%4) ((a+c)%4) := by
  rw [base3 hp _ _ _ _ _ _ ha,
    last3 1 1 2 a b c,
    last3 1 2 1 a b c,
    left3 1 1 2 a b c,
    right3 1 1 2 a b c]
  simp only [← sum_add_distrib, ← sum_neg_distrib]
  apply sum_congr rfl
  rintro ⟨j,l,k⟩ ht
  obtain ⟨he,hj,hl,hk,hjl,hjk⟩ := threeNZ ht
  simp only [frac3, Nat.cast_add, he]
  field_simp
  ring

theorem triangle_121 (hp : 5 < p) (a b c : ℕ) (ha : a < 4) (_hb : b < 4) (_hc : c < 4) :
    -H3 p 2 1 1 b c (3-a) =
      H3 p 2 1 1 b c ((a+c)%4) +
      H3 p 1 2 1 a ((a+b)%4) ((a+c)%4) +
      H3 p 1 2 1 b ((a+b)%4) ((a+c)%4) +
      H3 p 2 1 1 b ((a+b)%4) ((a+c)%4) := by
  rw [base3 hp _ _ _ _ _ _ ha,
    last3 2 1 1 a b c,
    left3 1 2 1 a b c,
    right3 1 2 1 a b c,
    right3 2 1 1 a b c]
  simp only [← sum_add_distrib, ← sum_neg_distrib]
  apply sum_congr rfl
  rintro ⟨j,l,k⟩ ht
  obtain ⟨he,hj,hl,hk,hjl,hjk⟩ := threeNZ ht
  simp only [frac3, Nat.cast_add, he]
  field_simp
  ring

theorem triangle_211 (hp : 5 < p) (a b c : ℕ) (ha : a < 4) (_hb : b < 4) (_hc : c < 4) :
    H3 p 1 1 2 b c (3-a) =
      H3 p 1 1 2 b c ((a+c)%4) +
      H3 p 1 1 2 a ((a+b)%4) ((a+c)%4) +
      H3 p 1 1 2 b ((a+b)%4) ((a+c)%4) +
      H3 p 1 2 1 a ((a+b)%4) ((a+c)%4) +
      H3 p 2 1 1 a ((a+b)%4) ((a+c)%4) +
      H3 p 1 2 1 b ((a+b)%4) ((a+c)%4) := by
  rw [base3 hp _ _ _ _ _ _ ha,
    last3 1 1 2 a b c,
    left3 1 1 2 a b c,
    right3 1 1 2 a b c,
    left3 1 2 1 a b c,
    left3 2 1 1 a b c,
    right3 1 2 1 a b c]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨j,l,k⟩ ht
  obtain ⟨he,hj,hl,hk,hjl,hjk⟩ := threeNZ ht
  simp only [frac3, Nat.cast_add, he]
  field_simp
  ring

end Four.WeightFour
