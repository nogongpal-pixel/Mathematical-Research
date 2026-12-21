import PPCenterScale
namespace Four.Tower.Centre
open Finset PrimePower
variable {p : ℕ} [hp : Fact p.Prime]
private theorem cop_index {i : ℕ} (hi : i+1 < p) : (i+1).Coprime (p^4) :=
  ((hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hi)).symm).pow_right 4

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

theorem full_harm_zero (h5 : 5<p) : (p:R p)^2 ∣ harmonic p (p-1) := by
  have hw := NumberTheory.wolstenholme_harmonic_pred_prime_modEq_zero (p:=p) (by omega)
  have he := integer_difference_dvd (p:=p) 0 (k:=2) (by decide)
    (x:=_root_.harmonic (p-1)) (by simpa using hw)
  rw [harmonic_cast (p:=p) (p-1) (by omega)] at he
  simpa only [Int.cast_zero,sub_zero] using he

theorem full_square_zero (h5 : 5<p) :
    (p:R p) ∣ ∑ i ∈ range (p-1), (((i:R p)+1)⁻¹)^2 := by
  have he := NumberTheory.quadraticHarmonic_pred_prime_modEq_zero (p:=p) (by omega)
  have hh := integer_difference_dvd (p:=p) 0 (k:=1) (by decide)
    (x:=NumberTheory.quadraticHarmonic (p-1)) (by simpa using he)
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

end Four.Tower.Centre
