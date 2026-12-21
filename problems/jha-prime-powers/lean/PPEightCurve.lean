import PPEightCurveLocal

namespace Four.Tower.PrimePower.Balance
open Finset Centre Centered Four.Tower.Harmonic Legendre
variable {p : ℕ} [hp : Fact p.Prime]

private theorem map_inv8 (a : R p) (h : IsUnit a) : proj p a⁻¹=(proj p a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right;rw [←map_mul,ZMod.mul_inv_of_unit _ h,map_one]

theorem odd_square_lift (h5 : 5 < p) :
    (p:R p) ∣ 2*(∑ i ∈ range (p/2),weight₀ p i * oddSquareR p (i+1))+
      7*rationalResidue p (_root_.bernoulli (p-3)) := by
  let B := _root_.bernoulli (p-3)
  have hb : proj p (rationalResidue p B)=Rat.zmodOf p B := by
    rw [rationalResidue,map_mul,map_intCast,map_inv8 _ ((ZMod.isUnit_iff_coprime _ _).mpr
      ((hp.out.coprime_iff_not_dvd.mpr (bernoulli_den_unit hp.out (by omega : p-3+1<p))).symm.pow_right 4)),
      map_natCast,Rat.zmodOf_def]
  have hr {k : ℕ} (hk : k≤p/2) : proj p (oddSquareR p k)=odd2 p k := by
    rw [oddSquareR,odd2,map_sum]
    apply sum_congr rfl;intro i hi
    have hi' := mem_range.mp hi
    have hw : IsUnit (2*(i:R p)+1) := by
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using
        cast_unit hp.out (2*i+1) (by omega) (by omega)
    rw [map_pow,map_inv8 _ hw,map_add,map_mul,map_natCast,map_ofNat,map_one]
  have H : proj p (∑ i ∈ range (p/2),weight₀ p i*oddSquareR p (i+1)) =
      ∑ i ∈ range (p/2),proj p (cn p (i+1))^2*odd2 p (i+1)*recip p i := by
    rw [map_sum]
    apply sum_congr rfl;intro i hi
    have hi' := mem_range.mp hi
    have hq : IsUnit ((i:R p)+1) := by simpa using cast_unit hp.out (i+1) (by omega) (by omega)
    change proj p (cn p (i+1)^2*((i:R p)+1)⁻¹*oddSquareR p (i+1))=_
    rw [map_mul,map_mul,map_pow,hr (by omega),map_inv8 _ hq,map_add,map_natCast,map_one,recip]
    ring
  apply dvd_proj.mpr
  rw [map_add,map_mul,map_mul,map_ofNat,map_ofNat,H,hb,jha_odd_square h5]
  dsimp only [B];ring

/-- Replacing the squared shifted odd numerator by its terminating factors
changes the positive VIII half by exactly 21 p³ B_{p−3} modulo p⁴. -/
theorem star8_sum (h5 : 5 < p) :
    (∑ s ∈ range (p/2+1),rationalResidue p (pos8star (half p 1) s)) =
    (∑ s ∈ range (p/2+1),(canonicalRow p .VIII).pos 1 s) +
      21*(p:R p)^3*rationalResidue p (_root_.bernoulli (p-3)) := by
  have z : rationalResidue p (pos8star (half p 1) 0)=1 := by
    rw [show pos8star (half p 1) 0=1 by simp [pos8star,rising]]
    simp [rationalResidue]
  rw [sum_range_succ' (fun s => rationalResidue p (pos8star (half p 1) s)),
    sum_range_succ' (fun s => (canonicalRow p .VIII).pos 1 s),z,(canonical_origin (p:=p) .VIII 1).1]
  have hh := sum_congr (s₁:=range (p/2)) rfl (fun i hi =>
    (star8_residue h5 (s:=i+1) (mem_range.mp hi)).unique hp.out
    (star8_value h5 (mem_range.mp hi)))
  rw [hh,sum_sub_distrib]
  have eqs : (∑ i ∈ range (p/2),6*(p:R p)^3*weight₀ p i*oddSquareR p (i+1)) =
      6*(p:R p)^3*∑ i ∈ range (p/2),weight₀ p i*oddSquareR p (i+1) := by
    rw [mul_sum];apply sum_congr rfl;intros;ring
  rw [eqs]
  obtain ⟨u,hu⟩ := odd_square_lift h5
  have pfour : (p:R p)^4=0 := by rw [←Nat.cast_pow];exact ZMod.natCast_self _
  linear_combination (norm:=ring_nf) -3*(p:R p)^3*hu-3*u*pfour

end Four.Tower.PrimePower.Balance
