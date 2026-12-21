import PPLehmerBridge
import PPCanonical
import PPCenter
open Finset

namespace Four.Tower.PrimePower
open Centre Centered
variable {p : ℕ} [hp : Fact p.Prime]

private theorem expand_E {n : ℕ} (hn : n<p) {b : ℚ} (hb : Rat.IsModIntegral p b) :
    Rat.QModEq (p^2) (E (b*p) n) (1+(p:ℚ)*b*(_root_.harmonic n)) := by
  let a (i : ℕ) := b*((i+1:ℕ):ℚ)⁻¹
  have hi (i) (h : i∈range n) : Rat.IsModIntegral p (a i) := by
    have ht : i+1<p := by have := mem_range.mp h; omega
    simpa [a, div_eq_mul_inv] using hb.div_natCast (Nat.succ_ne_zero i)
      (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) ht)).symm
  apply (Rat.qModEq_prod_one_add_mul_prime_sq _ _ hi).congr
  · unfold E a
    apply prod_congr rfl
    intro i _
    push_cast
    ring
  · simp only [a,_root_.harmonic,← mul_sum]
    ring

private theorem E_full {b : ℚ} (hb : Rat.IsModIntegral p b) (h5 : 5<p) :
    Rat.QModEq (p^2) (E (b*p) (p-1)) 1 := by
  have hh := NumberTheory.wolstenholme_harmonic_pred_prime_modEq_zero (p:=p) (by omega)
  have hlin := hh.mul_left ((Rat.isModIntegral_natCast (p^2) p).mul (hb.pow_right 2))
  exact (expand_E (by omega : p-1<p) hb).trans (by
    simpa only [mul_zero,add_zero] using (Rat.QModEq.refl (p^2) 1).add hlin)

private theorem E_half (h5 : 5<p) :
    Rat.QModEq (p^2) (E (-(p:ℚ)) (p/2)) (1+2*p*(fermatQ p:ℚ)) := by
  have hm : (p-1)/2 = p/2 := by have := hp.out.eq_two_or_odd; omega
  have hh := NumberTheory.harmonic_half_pred_prime_modEq_fermatQuotient (p:=p) (by omega)
  rw [fermat_quotient_as_nat h5,hm] at hh
  have hlin := hh.mul_left (Rat.isModIntegral_natCast (p^2) p).neg
  have htail := Rat.qModEq_mul_prime_pow_zero (p:=p) (k:=2) (m:=2)
    ((Rat.isModIntegral_natCast p (fermatQ p)).pow 2) (by decide)
  have hn : Rat.IsModIntegral p (-1) := (Rat.isModIntegral_one _).neg
  have he := expand_E (p:=p) (n:=p/2) (by omega) hn
  refine he.congr (by ring_nf) rfl |>.trans ?_
  exact ((Rat.QModEq.refl (p^2) 1).add (hlin.add htail.symm)).congr (by ring) (by ring)

private theorem exp8 (h5 : 5<p) : Rat.QModEq (p^2)
    ((256:ℚ)^(p-1)) (1+8*(p:ℚ)*fermatQ p) := by
  have hf := congrArg (fun t : ℕ => (t:ℚ)) (fermatQ_eq hp.out h5)
  push_cast at hf
  have h := Rat.qModEq_prod_one_add_mul_prime_sq (p:=p) (range 8) (fun _ => (fermatQ p:ℚ))
    (fun _ _ => Rat.isModIntegral_natCast _ _)
  refine h.congr ?_ ?_
  · simp only [prod_const,card_range]
    rw [← hf, ← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  · simp
    ring

/-- First correction to the central term at the starting prime. -/
theorem center7_base_modsq (h5 : 5<p) : ∃ e : R p,
    (canonicalRow p .VII).center 1 = 1-3*(p:R p)*logApprox p+(p:R p)^2*e := by
  have hp1 := canonical_length h5 1
  simp only [half,pow_one] at hp1
  have ht : 2*(p/2)=p-1 := by omega
  have he1 := E_full (Rat.isModIntegral_one p) h5
  have hc2 := (hp.out.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2<p))).symm
  have hb2 : Rat.IsModIntegral p (1/2) := by
    exact_mod_cast (Rat.isModIntegral_one p).div_natCast (by decide : (2:ℕ) ≠ 0) hc2
  have he2 := E_full hb2 h5
  have ev := (he1.pow (he1.isModIntegral_left (Rat.isModIntegral_one _)) 3).mul
      ((he1.isModIntegral_left (Rat.isModIntegral_one _)).pow 3)
      (Rat.isModIntegral_one _) he2
  have d := E_half h5
  let q : ℚ := (fermatQ p:ℚ)
  have iz (n : ℤ) : Rat.IsModIntegral (p^2) (n:ℚ) := Rat.isModIntegral_intCast _ _
  have iu : Rat.IsModIntegral (p^2) (1+2*p*q) := by
    simpa [q] using iz (1+2*(p:ℤ)*fermatQ p)
  have base := ev.mul (ev.isModIntegral_left (by simpa using Rat.isModIntegral_one (p^2)))
    iu d
  have cx := center7 (p/2)
  dsimp only at cx
  rw [hp1,ht] at cx
  simp only [one_mul,one_pow,mul_one] at base
  rw [show (1/2:ℚ)*p=(p:ℚ)/2 by ring] at base
  have izt : Rat.IsModIntegral (p^2) (1-6*p*q) := by simpa [q] using iz (1-6*(p:ℤ)*fermatQ p)
  have ep := (exp8 h5).mul_left izt
  have er : Rat.QModEq (p^2) ((1-6*p*q)*(1+8*(p:ℚ)*q)) (1+2*p*q) := by
    have hz := Rat.qModEq_mul_prime_pow_zero (p:=p) (k:=2) (m:=2)
      (Rat.isModIntegral_intCast p (-48*(fermatQ p:ℤ)^2)) (by decide)
    push_cast at hz
    exact ((Rat.QModEq.refl (p^2) (1+2*(p:ℚ)*q)).add hz).congr (by dsimp [q];ring) (by ring)
  have c8 : Rat.IsModIntegral (p^2) ((1/256:ℚ)^(p-1)) := by
    apply Rat.IsModIntegral.pow
    have hn : (256:ℕ).Coprime (p^2) := by simpa using (hc2.pow_left 8).pow_right 2
    exact_mod_cast (Rat.isModIntegral_one (p^2)).div_natCast (by decide : (256:ℕ) ≠ 0) hn
  have hwhole := (base.trans ((ep.trans er).symm)).mul_left c8
  have hc : Rat.QModEq (p^2) (V L₀ p (p/2+1)/(p:ℚ)^2) (1-6*p*q) := by
    apply hwhole.congr
    · rw [cx]; ring
    · rw [one_div, inv_pow]
      field_simp
  let z : ℤ := 1-6*p*(fermatQ p:ℤ)
  have hz : Rat.QModEq (p^2) (V L₀ p (p/2+1)/(p:ℚ)^2) (z:ℚ) := by simpa [z,q] using hc
  obtain ⟨e,he⟩ := integer_difference_dvd z (by decide : 1 ≤2) hz
  refine ⟨e-3*(fermatQ p:R p)^2,?_⟩
  change rationalResidue p (entry .VII (half p 1) (half p 1) / (p:ℚ)^(2*1)) = _
  simp only [half,pow_one,Nat.mul_one,entry,rightSide,hp1]
  change rationalResidue p _ - (z:R p) = _ at he
  dsimp only [z] at he
  push_cast at he
  unfold logApprox
  linear_combination he

end Four.Tower.PrimePower
