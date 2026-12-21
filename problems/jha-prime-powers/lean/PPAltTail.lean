import PPAltReflect

namespace Four.Tower.PrimePower
open Finset Four.Tower.Harmonic
variable {p : ℕ} [hp : Fact p.Prime]

private def posT (p k : ℕ) : R p := (-1:R p)^k*(k.centralBinom:R p)*(k:R p)⁻¹^2
private def invT (p k : ℕ) : R p := (-1:R p)^k*(k:R p)⁻¹^3*(k.centralBinom:R p)⁻¹

private lemma cell (h5 : 5<p) {k : ℕ} (hk : 0 < k) (hm : k≤p/2) :
    (p:R p)^2 ∣ posT p (p-k) - 2*(p:R p)*invT p k := by
  let a := (k:R p)⁻¹
  let b := ((p-k:ℕ):R p)⁻¹
  let V := (k.centralBinom:R p)
  let W := ((p-k).centralBinom:R p)
  let u := V⁻¹
  let s := (-1:R p)^k
  have eA : (k:R p)*a=1 := ZMod.mul_inv_of_unit _ (cast_unit hp.out _ hk (by omega))
  have eB : ((p:R p)-k)*b=1 := by
    rw [←Nat.cast_sub (by omega : k≤p)]
    exact ZMod.mul_inv_of_unit _ (cast_unit hp.out _ (by omega) (by omega))
  have hu : V*u=1 := by
    have ho := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
    have cop : k.centralBinom.Coprime p := (hp.out.coprime_choose_of_lt
      (by omega : 2*k<p) (by omega)).symm
    exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr (cop.pow_right _))
  have sumInv : a+b=(p:R p)*a*b := by linear_combination -a*eB-b*eA
  obtain ⟨r,hr⟩ := reflected_binomial (p:=p) h5 hk hm
  change (k:R p)*V*W+2*(p:R p)=_ at hr
  have news : W+2*(p:R p)*a*u=(p:R p)^2*r*a*u := by
    linear_combination (norm:=ring_nf) a*u*hr-W*V*u*eA-W*hu
  have hs1 : (-1:R p)^(p-k)*s = -1 := by
    rw [show s=(-1:R p)^k from rfl,←pow_add,Nat.sub_add_cancel (by omega)]
    exact (hp.out.odd_of_ne_two (by omega)).neg_one_pow
  have hs2 : s^2=1 := by dsimp only [s];rw [pow_right_comm];norm_num
  have hs : (-1:R p)^(p-k) = -s := by
    linear_combination (norm:=ring_nf) s*hs1-(-1:R p)^(p-k)*hs2
  unfold posT invT
  rw [hs]
  change (p:R p)^2 ∣ -s*W*b^2 - 2*(p:R p)*(s*a^3*u)
  refine ⟨-s*r*a*u*b^2+2*s*a^2*u*b*(b-a),?_⟩
  linear_combination (norm:=ring_nf) -s*b^2*news + 2*(p:R p)*s*a*u*(b-a)*sumInv

/-- Reflection identifies the high half of the alternating central-binomial
sum with twice p times the single inverse-binomial moment. -/
theorem alt_tail (h5 : 5<p) :
    (p:R p)^2 ∣ (∑ i∈range (p-1), (-1:R p)^(i+1)*((i+1).centralBinom:R p)*qinv p i^2) -
      (∑ i∈range (p/2), (-1:R p)^(i+1)*((i+1).centralBinom:R p)*qinv p i^2) -
      2*(p:R p)*∑ i∈range (p/2), (-1:R p)^(i+1)*qinv p i^3*((i+1).centralBinom:R p)⁻¹ := by
  let m := p/2
  have ho := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
  have hm : m+m+1=p := by dsimp [m];omega
  have e : (∑ i∈range (p-1), posT p (i+1)) -
      (∑ i∈range m, posT p (i+1))=∑ i∈range m, posT p (p-(i+1)) := by
    rw [show p-1=m+m by omega,sum_range_add,add_sub_cancel_left]
    rw [←sum_range_reflect (fun i => posT p (m+i+1))]
    apply sum_congr rfl
    intro i hi
    congr 1
    have := mem_range.mp hi
    omega
  have H : (p:R p)^2 ∣ (∑ i∈range (p-1),posT p (i+1)) - (∑ i∈range m,posT p (i+1)) -
      2*(p:R p)*∑ i∈range m, invT p (i+1) := by
    rw [e,mul_sum,←sum_sub_distrib]
    exact dvd_sum (fun i hi => cell h5 (Nat.zero_lt_succ i) (mem_range.mp hi))
  simpa only [posT,invT,qinv,m,Nat.cast_succ] using H

end Four.Tower.PrimePower
