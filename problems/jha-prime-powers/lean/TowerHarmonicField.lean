import Mathlib.Algebra.Field.ZMod
import TowerHarmonic
import TowerHarmonicDouble

namespace Four.Tower.Harmonic
open Finset
variable {p : ℕ} [hp : Fact p.Prime]

def proj (p : ℕ) : R p →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide : 4 ≠ 0)) _

theorem dvd_proj {x : R p} : (p:R p) ∣ x ↔ proj p x = 0 := by
  constructor
  · rintro ⟨z,rfl⟩; rw [map_mul,map_natCast,ZMod.natCast_self,zero_mul]
  · intro h
    have hval : (x.val:ZMod p)=0 := by
      have h' := congrArg (proj p) (ZMod.natCast_zmod_val x)
      rw [map_natCast,h] at h'
      exact h'
    obtain ⟨n,hn⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hval
    refine ⟨n,?_⟩
    conv_lhs => rw [← ZMod.natCast_zmod_val x,hn,Nat.cast_mul]

private theorem small {i : ℕ} (hi : 0 < i) (hi' : i < p) : (i:ZMod p)≠0 := by
  intro h
  exact hi'.not_ge (Nat.le_of_dvd hi ((ZMod.natCast_eq_zero_iff _ _).mp h))

private theorem inv_of_unit (x : R p) (hu : IsUnit x) :
    proj p x⁻¹ = (proj p x)⁻¹ := by
  have h := congrArg (proj p) (ZMod.mul_inv_of_unit x hu)
  rw [map_mul,map_one] at h
  exact eq_inv_of_mul_eq_one_right h

private theorem proj_harm {i : ℕ} (hi : i < p) : proj p (harmonic p i) = finiteH i := by
  simp only [harmonic,finiteH,map_sum]
  apply sum_congr rfl;intro j hj
  have h : IsUnit ((j:R p)+1) := by
    simpa using cast_unit hp.out (j+1) (by omega) (by have := mem_range.mp hj;omega)
  rw [inv_of_unit _ h,map_add,map_natCast,map_one]

private theorem half_mod (h5 : 5 < p) : 2*((p/2:ℕ):ZMod p)+1=0 := by
  have hodd := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
  have h : p=2*(p/2)+1 := by omega
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,ZMod.natCast_self] using
    (congrArg (fun j : ℕ => (j:ZMod p)) h).symm

private theorem cn_choose (h5 : 5 < p) (i : ℕ) (hi : i≤p/2) :
    proj p (cn p i)^2 = ((p/2).choose i:ZMod p)^2 := by
  induction i with
  | zero => simp [cn,Nat.centralBinom_zero]
  | succ i ih =>
    have hq : IsUnit ((i:R p)+1) := by simpa using cast_unit hp.out (i+1) (by omega) (by omega)
    have h2 : IsUnit (2:R p) := by simpa using cast_unit hp.out 2 (by omega) (by omega)
    have h₂ : (2:ZMod p)≠0 := by simpa using small (p:=p) (i:=2) (by omega) (by omega)
    have hi' : (i:ZMod p)+1≠0 := by simpa using small (p:=p) (i:=i+1) (by omega) (by omega)
    have hc := congrArg (fun j : ℕ => (j:ZMod p)) (Nat.choose_succ_right_eq (p/2) i)
    simp only [Nat.cast_mul,Nat.cast_sub (by omega : i≤p/2),Nat.cast_succ] at hc
    have hhalf : ((p/2:ℕ):ZMod p) = -1/2 := by
      apply (eq_div_iff h₂).mpr
      linear_combination half_mod (p:=p) h5
    have hr := eq_div_iff hi' |>.mpr hc
    rw [hhalf] at hr
    rw [cn_step hp.out h5 _ (by omega)]
    simp only [qinv,map_mul,map_add,map_natCast,map_ofNat,map_one,inv_of_unit _ hq,inv_of_unit _ h2,
      mul_pow,ih (by omega),hr]
    field_simp
    ring

private theorem reflect_H (h5 : 5 < p) (i : ℕ) (hi : i≤p/2) :
    (finiteH (p/2-i):ZMod p)-finiteH (p/2) = 2*finiteH (2*i)-finiteH i := by
  induction i with
  | zero => simp [finiteH]
  | succ i ih =>
    have step (n : ℕ) : (finiteH (n+1):ZMod p) = finiteH n+((n:ZMod p)+1)⁻¹ := by simp [finiteH,sum_range_succ]
    have hnat : p/2-i=p/2-(i+1)+1 := by omega
    have hxy : ((p/2-(i+1):ℕ):ZMod p)+1 = ((p/2:ℕ):ZMod p)-i := by
      rw [Nat.cast_sub (by omega : i+1≤p/2),Nat.cast_succ]; ring
    have h := ih (by omega)
    rw [hnat,step,hxy] at h
    have h₂ : (2:ZMod p)≠0 := by simpa using small (p:=p) (i:=2) (by omega) (by omega)
    have hhalf : ((p/2:ℕ):ZMod p) = -1/2 := by
      apply (eq_div_iff h₂).mpr
      linear_combination half_mod (p:=p) h5
    have hOdd : 2*(i:ZMod p)+1≠0 := by simpa using small (p:=p) (i:=2*i+1) (by omega) (by omega)
    have hI : (i:ZMod p)+1≠0 := by simpa using small (p:=p) (i:=i+1) (by omega) (by omega)
    rw [Nat.mul_succ,step (2*i+1),step (2*i),step i]
    push_cast
    rw [hhalf] at h
    have e : (-1/2-(i:ZMod p))⁻¹ + 2*((2*(i:ZMod p)+1+1)⁻¹ + (2*(i:ZMod p)+1)⁻¹) - ((i:ZMod p)+1)⁻¹ = 0 := by
      rw [show -1/2-(i:ZMod p)=-(2*i+1)/2 by field_simp;ring,
        show 2*(i:ZMod p)+1+1=2*(i+1) by ring]
      field_simp
      ring
    linear_combination h - e


private theorem proj_qinv {i : ℕ} (hi : i+1<p) :
    proj p (qinv p i)=((i:ZMod p)+1)⁻¹ := by
  have h : IsUnit ((i:R p)+1) := by simpa using cast_unit hp.out (i+1) (by omega) hi
  rw [qinv,inv_of_unit _ h,map_add,map_natCast,map_one]

private theorem proj_weight₀ (h5 : 5 < p) (i : ℕ) (hi : i < p/2) :
    proj p (weight₀ p i) = ((p/2).choose (i+1):ZMod p)^2*((i:ZMod p)+1)⁻¹ := by
  change proj p (cn p (i+1)^2 * qinv p i) = _
  rw [map_mul,map_pow,cn_choose h5 _ (by omega),proj_qinv (by omega)]

/-- The second block sum expressed by the two half-interval harmonic sums. -/
theorem weight_one_half (h5 : 5 < p) :
    (p:R p) ∣ (∑ i ∈ range (p/2), weight₁ p i) - 2*(harmonic p (p/2))^2 +
      ∑ i ∈ range (p/2), (qinv p i)^2 := by
  apply dvd_proj.mpr
  let m := p/2
  have hodd := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
  have hcomb := harmonic_double (F:=ZMod p) (n:=m)
    (fun j hj hj' => small hj (by dsimp [m] at hj';omega))
    (by simpa using small (p:=p) (i:=2) (by omega) (by omega))
  have h0 := weight_zero_half hp.out h5
  have h0' : (p:R p) ∣ (∑ i ∈ range m,weight₀ p i) + 2 * harmonic p m :=
    (dvd_pow_self _ (by decide : 2≠0)).trans h0
  have h0p := dvd_proj.mp h0'
  rw [map_add,map_sum,map_mul,map_ofNat,proj_harm (by dsimp [m];omega)] at h0p
  have hsum := sum_congr (s₁:=range m) rfl (fun i hi => proj_weight₀ h5 i (mem_range.mp hi))
  rw [hsum] at h0p
  have hpoint (i : ℕ) (hi : i<m) :
      proj p (weight₁ p i) = -((m.choose (i+1):ZMod p)^2 *
      (((i:ZMod p)+1)⁻¹^2 - 2*(finiteH (m-(i+1)) - finiteH (i+1))*((i:ZMod p)+1)⁻¹))
      -2*finiteH m*(((m.choose (i+1):ZMod p)^2)*((i:ZMod p)+1)⁻¹) := by
    have h := reflect_H (p:=p) h5 (i+1) (by omega)
    have h2i : 2*(i+1)<p := by dsimp [m] at hi;omega
    change proj p (weight₀ p i*(4*(harmonic p (2*(i+1))-harmonic p (i+1)) - qinv p i)) = _
    rw [map_mul,proj_weight₀ h5 i hi,map_sub,map_mul,map_ofNat,map_sub,
      proj_harm h2i,proj_harm (by omega),proj_qinv (by omega)]
    dsimp [m] at *
    linear_combination (norm := ring_nf) -2*((p/2).choose (i+1):ZMod p)^2*((i:ZMod p)+1)⁻¹*h
  have h1 := sum_congr (s₁:=range m) rfl (fun i hi => hpoint i (mem_range.mp hi))
  simp only [sum_sub_distrib,sum_neg_distrib,← mul_sum,hcomb] at h1
  rw [map_add,map_sub,map_mul,map_pow,map_ofNat,proj_harm (by omega),map_sum,map_sum]
  have hsq := sum_congr (s₁:=range m) rfl (fun i hi =>
    congrArg (fun x : ZMod p => x^2) (proj_qinv (p:=p) (i:=i) (by have := mem_range.mp hi;dsimp [m] at this;omega)))
  simp only [map_pow] 
  rw [hsq]
  dsimp only [m] at h0p h1 ⊢
  linear_combination (norm := ring_nf) h1 - 2*finiteH (p/2)*h0p

theorem weighted_aux (h5 : 5 < p)
    (hleh : (p:R p)^2 ∣ harmonic p (p/2)+logApprox p)
    (hsq : (p:R p) ∣ ∑ i ∈ range (p/2), qinv p i^2) :
    Aux p (logApprox p) (weight₀ p) (weight₁ p) := by
  apply explicit_aux hp.out h5
  · obtain ⟨a,ha⟩ := weight_zero_half hp.out h5
    obtain ⟨b,hb⟩ := hleh
    refine ⟨a-2*b,?_⟩
    linear_combination ha - 2*hb
  · obtain ⟨a,ha⟩ := weight_one_half (p:=p) h5
    obtain ⟨b,hb⟩ := (dvd_pow_self _ (by decide : 2≠0)).trans hleh
    obtain ⟨c,hc⟩ := hsq
    refine ⟨a+2*b*(harmonic p (p/2)-logApprox p)-c,?_⟩
    linear_combination (norm := ring_nf) ha+2*(harmonic p (p/2)-logApprox p)*hb-hc

end Four.Tower.Harmonic
