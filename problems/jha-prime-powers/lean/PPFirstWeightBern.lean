import PPJha46Ring

namespace Four.Tower.PrimePower
open Four.Tower.Harmonic Legendre Finset
variable {p : ℕ} [hp : Fact p.Prime]

def oddSquareR (p n : ℕ) : R p := ∑ i ∈ range n, (2*(i:R p)+1)⁻¹^2

theorem kap_correction (h5 : 5 < p) {n : ℕ} (hn : n≤p/2) :
    kap (qinv p) ((p/2:ℕ):R p) n = cn p n^2 * (1-(p:R p)^2*oddSquareR p n) := by
  let m : R p := (p/2:ℕ)
  have hodd := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
  have h₂ : (2:R p)*2⁻¹=1 :=
    ZMod.mul_inv_of_unit _ (by simpa using cast_unit hp.out 2 (by omega) (by omega))
  have hm : (p:R p)=2*m+1 := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using
      congrArg (fun i : ℕ => (i:R p)) (show p=2*(p/2)+1 by omega)
  have h₄ : (p:R p)^4=0 := by rw [←Nat.cast_pow];exact ZMod.natCast_self _
  induction n with
  | zero => simp [cn,oddSquareR,kap,Nat.centralBinom_zero]
  | succ i ih =>
    let w : R p := 2*i+1
    let z := ((i:R p)-m)*(i+1+m)
    have hw : w*w⁻¹=1 := ZMod.mul_inv_of_unit _ (by
      simpa only [w,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using
        cast_unit hp.out (2*i+1) (by omega) (by omega))
    have hz : 4*z=w^2-(p:R p)^2 := by rw [hm];dsimp [z,w];ring
    have hz2 : z=(w*2⁻¹)^2*(1-(p:R p)^2*w⁻¹^2) := by
      calc
        z = (w^2-(p:R p)^2)*(2:R p)⁻¹^2 := by
          linear_combination (norm:=ring_nf) (2:R p)⁻¹^2*hz-z*(2*2⁻¹+1)*h₂
        _ = _ := by linear_combination (norm:=ring_nf) (p:R p)^2*2⁻¹^2*(w*w⁻¹+1)*hw
    rw [kap,ih (by omega),cn_step hp.out h5 _ (by omega)]
    change cn p i^2*(1-(p:R p)^2*oddSquareR p i)*((i:R p)-m)*(i+1+m)*qinv p i^2 =
      (cn p i*w*qinv p i*2⁻¹)^2 * (1-(p:R p)^2*oddSquareR p (i+1))
    rw [show oddSquareR p (i+1)=oddSquareR p i+w⁻¹^2 by simp only [oddSquareR,sum_range_succ,w]]
    rw [show cn p i^2*(1-(p:R p)^2*oddSquareR p i)*((i:R p)-m)*(i+1+m) =
      cn p i^2*(1-(p:R p)^2*oddSquareR p i)*z by dsimp [z];ring,hz2]
    linear_combination (norm:=ring_nf) (cn p i*w*2⁻¹*qinv p i)^2*oddSquareR p i*w⁻¹^2*h₄

private theorem map_inv (a : R p) (h : IsUnit a) : proj p a⁻¹=(proj p a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right;rw [←map_mul,ZMod.mul_inv_of_unit _ h,map_one]

theorem weight_zero_bernoulli (h5 : 5 < p) :
    (p:R p)^3 ∣ 2*(∑ i ∈ range (p/2),weight₀ p i)+4*harmonic p (p/2)+
      7*(p:R p)^2*rationalResidue p (_root_.bernoulli (p-3)) := by
  let B := _root_.bernoulli (p-3)
  let Rsum := ∑ i ∈ range (p/2),cn p (i+1)^2*oddSquareR p (i+1)*qinv p i
  have hc : (p:R p) ∣ 2*Rsum+7*rationalResidue p B := by
    apply dvd_proj.mpr
    have hb : proj p (rationalResidue p B)=Rat.zmodOf p B := by
      rw [rationalResidue,map_mul,map_intCast,map_inv _ ((ZMod.isUnit_iff_coprime _ _).mpr
        ((hp.out.coprime_iff_not_dvd.mpr (bernoulli_den_unit hp.out (by omega : p-3+1<p))).symm.pow_right 4)),
        map_natCast,Rat.zmodOf_def]
    have hr {k : ℕ} (hk : k≤p/2) : proj p (oddSquareR p k)=odd2 p k := by
      rw [oddSquareR,odd2,map_sum]
      apply sum_congr rfl;intro i hi
      have hi' := mem_range.mp hi
      have hw : IsUnit (2*(i:R p)+1) := by
        simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using
          cast_unit hp.out (2*i+1) (by omega) (by omega)
      rw [map_pow,map_inv _ hw,map_add,map_mul,map_natCast,map_ofNat,map_one]
    have H : proj p Rsum = ∑ i ∈ range (p/2),proj p (cn p (i+1))^2*odd2 p (i+1)*recip p i := by
      simp only [Rsum,map_sum]
      apply sum_congr rfl;intro i hi
      have hi' := mem_range.mp hi
      have hq : IsUnit ((i:R p)+1) := by simpa using cast_unit hp.out (i+1) (by omega) (by omega)
      rw [map_mul,map_mul,map_pow,hr (by omega),qinv,map_inv _ hq,map_add,map_natCast,map_one,recip]
    rw [map_add,map_mul,map_mul,map_ofNat,map_ofNat,H,hb,jha_odd_square h5]
    dsimp only [B];ring
  have hK := weighted_kap (qinv p) (p/2) (fun i hi => qinv_ok hp.out (by omega))
  change ∑ i ∈ range (p/2), kap (qinv p) (p/2:ℕ) (i+1)*qinv p i = -2*harmonic p (p/2) at hK
  have hh : (∑ i ∈ range (p/2),weight₀ p i) - (p:R p)^2*Rsum = -2*harmonic p (p/2) := by
    rw [← hK]
    simp only [Rsum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl;intro i hi
    rw [kap_correction h5 (mem_range.mp hi)]
    change cn p (i+1)^2*qinv p i - _ = _
    ring
  obtain ⟨q,hq⟩ := hc
  dsimp only [B] at hq
  refine ⟨q,?_⟩
  linear_combination (norm:=ring_nf) 2*hh+(p:R p)^2*hq

end Four.Tower.PrimePower
