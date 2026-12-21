import PPInverseSun
import PPCancelP
import PPTauraso
import PPNegativeBase

namespace Four.Tower.PrimePower
open Finset Harmonic
variable {p : ℕ} [hp : Fact p.Prime]

private def altCentral (p n : ℕ) : R p :=
  ∑ i ∈ range n, (-1:R p)^(i+1)*((i+1).centralBinom:R p)*qinv p i^2
private def altInv (p : ℕ) : R p :=
  ∑ i ∈ range (p/2), (-1:R p)^(i+1)*qinv p i^3*((i+1).centralBinom:R p)⁻¹

/-- Sun's squared inverse binomial sum from the reflected alternating
central-binomial tail and lower-half endpoint. -/
theorem inverse_of_endpoints (h5 : 5 < p)
    (lower : (p:R p)^2 ∣ 15*altCentral p (p/2) - 56*(p:R p)*rationalResidue p (_root_.bernoulli (p-3)))
    (tail : (p:R p)^2 ∣ altCentral p (p-1)-altCentral p (p/2)-2*(p:R p)*altInv p) :
    inverseMoment p = -14*Rat.zmodOf p (_root_.bernoulli (p-3)) := by
  let B := _root_.bernoulli (p-3)
  have full : (p:R p)^2 ∣ 15*altCentral p (p-1)+4*(p:R p)*rationalResidue p B :=
    DualApery.alternating_full_bernoulli h5
  obtain ⟨a,ha⟩ := full; obtain ⟨b,hb⟩ := lower; obtain ⟨c,hc⟩ := tail
  change 15*altCentral p (p/2)-56*(p:R p)*rationalResidue p B=_ at hb
  have h : (p:R p)^2 ∣ (p:R p)*(30*(altInv p+2*rationalResidue p B)) := by
    refine ⟨a-b-15*c,?_⟩; linear_combination ha-hb-15*hc
  have hcanc := DualApery.cancel_tower_prime (r:=1) (by decide) h
  rw [pow_one] at hcanc
  have hf := dvd_proj.mp hcanc
  have hinv (z : R p) (hz : IsUnit z) : proj p z⁻¹=(proj p z)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [←map_mul,ZMod.mul_inv_of_unit _ hz,map_one]
  have hB : proj p (rationalResidue p B)=Rat.zmodOf p B := by
    have hu : IsUnit (B.den:R p) := (ZMod.isUnit_iff_coprime _ _).mpr
      ((hp.out.coprime_iff_not_dvd.mpr (bernoulli_den_unit hp.out (by omega : p-3+1<p))).symm.pow_right 4)
    rw [rationalResidue,map_mul,map_intCast,hinv _ hu,map_natCast,Rat.zmodOf_def]
  have hA : proj p (altInv p) = ∑ i ∈ range (p/2),(-1:ZMod p)^(i+1)/
      (((i:ZMod p)+1)^3*((i+1).centralBinom:ZMod p)) := by
    unfold altInv
    rw [map_sum]; apply sum_congr rfl
    intro i hi
    have ho := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
    have hi' := mem_range.mp hi
    have hu : IsUnit ((i+1).centralBinom:R p) := (ZMod.isUnit_iff_coprime _ _).mpr
      ((hp.out.coprime_choose_of_lt (by omega : 2*(i+1)<p) (by omega)).symm.pow_right 4)
    have hiu : IsUnit ((i:R p)+1) := by simpa using cast_unit hp.out (i+1) (by omega) (by omega)
    simp only [qinv,map_mul,map_pow,map_neg,map_one,hinv _ hu,hinv _ hiu,map_natCast,map_add,
      div_eq_mul_inv,mul_inv_rev,inv_pow]
    ring
  simp only [map_mul,map_ofNat,map_add,hA,hB] at hf
  have hne (n : ℕ) (h1 : 0<n) (h2 : n<p) : (n:ZMod p)≠0 :=
    fun he => Nat.not_dvd_of_pos_of_lt h1 h2 ((ZMod.natCast_eq_zero_iff ..).mp he)
  have hu : (30:ZMod p)≠0 := by
    rw [show (30:ZMod p)=2*3*5 by norm_num]
    exact mul_ne_zero (mul_ne_zero (hne 2 (by decide) (by omega)) (hne 3 (by decide) (by omega)))
      (hne 5 (by decide) (by omega))
  have hv := (mul_eq_zero.mp hf).resolve_left hu
  rw [inverseMoment,Four.Apery.inverse_reduction h5]
  change _ = -14*Rat.zmodOf p B
  linear_combination 5*hv

end Four.Tower.PrimePower
