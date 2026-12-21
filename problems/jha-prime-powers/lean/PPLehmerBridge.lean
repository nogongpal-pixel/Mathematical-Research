import PPLehmer
import Four.TowerExtra

namespace Four.Tower.PrimePower
open Finset
variable {p : ℕ} [hp : Fact p.Prime]

private theorem cop_index {i : ℕ} (hi : i+1 < p) : (i+1).Coprime (p^4) :=
  ((hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hi)).symm).pow_right 4

theorem fermat_quotient_as_nat (h5 : 5<p) : NumberTheory.fermatQuotientRat p 2 = (fermatQ p : ℚ) := by
  rw [NumberTheory.fermatQuotientRat_def]
  have h := congrArg (fun t : ℕ => (t : ℚ)) (fermatQ_eq hp.out h5)
  push_cast at h
  push_cast
  apply (div_eq_iff (Nat.cast_ne_zero.mpr hp.out.ne_zero)).mpr
  linarith

private theorem harmonic_cast (n : ℕ) (hn : n<p) :
    Rat.zmodOf (p^4) (_root_.harmonic n) = harmonic p n := by
  rw [_root_.harmonic, Rat.zmodOf_sum]
  · unfold harmonic
    apply sum_congr rfl
    intro i hi
    rw [Rat.zmodOf_natCast_inv (Nat.succ_ne_zero _) (cop_index (by have := mem_range.mp hi; omega)),
      Nat.cast_succ]
  · intro i hi
    simpa only [one_div] using (Rat.isModIntegral_one (p^4)).div_natCast
      (Nat.succ_ne_zero _) (cop_index (by have := mem_range.mp hi; omega))

omit hp in
theorem integer_difference_dvd {x : ℚ} (z : ℤ) {k : ℕ} (hk : 1 ≤ k)
    (h : Rat.QModEq (p^k) x (z : ℚ)) :
    (p : R p)^k ∣ Rat.zmodOf (p^4) x - (z:R p) := by
  let d := x - (z:ℚ)
  have hd : Rat.IsModIntegral (p^4) d :=
    (h.1.coprime_dvd_right (dvd_pow_self p (by omega : k ≠ 0))).pow_right 4
  have he : Rat.zmodOf (p^4) x = Rat.zmodOf (p^4) d + (z:R p) := by
    rw [← Rat.zmodOf_intCast (p^4) z, ← Rat.zmodOf_add hd (Rat.isModIntegral_intCast _ _)]
    simp [d]
  rw [he, add_sub_cancel_right]
  obtain ⟨a, ha⟩ := h.2
  refine ⟨(a:R p)*(d.den:R p)⁻¹, ?_⟩
  change (d.num:R p)*(d.den:R p)⁻¹ = _
  change d.num = _ at ha
  rw [ha]
  push_cast
  ring

theorem lehmer_half (h5 : 5<p) :
    (p:R p)^2 ∣ harmonic p (p/2) + logApprox p := by
  have hm : (p-1)/2 = p/2 := by
    have := hp.out.eq_two_or_odd; omega
  let z : ℤ := -2 * (fermatQ p : ℤ) + p*(fermatQ p : ℤ)^2
  have he : Rat.QModEq (p^2) (_root_.harmonic (p/2)) (z:ℚ) := by
    have hh := NumberTheory.harmonic_half_pred_prime_modEq_fermatQuotient (p:=p) (by omega)
    rw [fermat_quotient_as_nat h5,hm] at hh
    simpa [z] using hh
  have hh := integer_difference_dvd z (by decide : 1 ≤ 2) he
  rw [harmonic_cast _ (by omega)] at hh
  dsimp [z] at hh
  push_cast at hh
  unfold logApprox
  convert hh using 1
  ring

theorem half_square_zero (h5 : 5<p) :
    (p:R p) ∣ ∑ i ∈ range (p/2), (((i:R p)+1)⁻¹)^2 := by
  have hm : (p-1)/2 = p/2 := by
    have := hp.out.eq_two_or_odd; omega
  have he := NumberTheory.quadraticHarmonic_half_pred_prime_modEq_zero (p:=p) (by omega)
  rw [hm] at he
  have hh := integer_difference_dvd (p:=p) 0 (k:=1) (by decide)
    (x:=NumberTheory.quadraticHarmonic (p/2)) (by simpa using he)
  simp only [pow_one, Int.cast_zero, sub_zero] at hh
  rw [NumberTheory.quadraticHarmonic_def, Rat.zmodOf_sum] at hh
  · convert hh using 1
    apply sum_congr rfl
    intro i hi
    have hc := cop_index (p:=p) (i:=i) (by have := mem_range.mp hi; omega)
    have hu := (ZMod.isUnit_iff_coprime (i+1) (p^4)).mpr hc
    have hsq : IsUnit ((((i+1)^2 : ℕ) : R p)) := (ZMod.isUnit_iff_coprime _ _).mpr (hc.pow_left 2)
    rw [show (((i+1 : ℕ):ℚ)^2)⁻¹ = ((((i+1)^2 : ℕ):ℚ))⁻¹ by push_cast; rfl,
      Rat.zmodOf_natCast_inv (pow_ne_zero _ (Nat.succ_ne_zero _)) (hc.pow_left 2)]
    apply hsq.mul_right_cancel
    rw [ZMod.inv_mul_of_unit _ hsq, Nat.cast_pow]
    change ((i:R p)+1)⁻¹ ^ 2 * ((i+1 : ℕ):R p)^2 = 1
    rw [show (i:R p)+1 = ((i+1 : ℕ):R p) by push_cast; rfl,
      ← mul_pow, ZMod.inv_mul_of_unit _ hu, one_pow]
  · intro i hi
    have hc := cop_index (p:=p) (i:=i) (by have := mem_range.mp hi; omega)
    convert (Rat.isModIntegral_one (p^4)).div_natCast (pow_ne_zero 2 (Nat.succ_ne_zero i))
      (hc.pow_left 2) using 1
    push_cast
    ring

end Four.Tower.PrimePower
