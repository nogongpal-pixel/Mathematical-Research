import PPBalanceEightStar
import PPBulk
import PPFirstWeightBern

namespace Four.Tower.PrimePower.Balance
open Finset Centre Centered Four.Tower.Harmonic
variable {p : ℕ} [hp : Fact p.Prime]

private def slot8 (p i : ℕ) : ℚ :=
  1 - (2*(p:ℚ)/(2*(i:ℚ)+1-3*p))^2

private theorem factor8 (h5 : 5 < p) {s : ℕ} (hs : s≤p/2) :
    let m := half p 1
    pos8star m s = (entry .VIII m (m+s)/entry .VIII m m) * ∏ i ∈ range s,slot8 p i := by
  let m := half p 1
  have hm : m=p/2 := by simp only [m,half,pow_one]
  have hH : height m=(p:ℚ)/2 := by
    have he := congrArg (fun t : ℕ => (t:ℚ)) (canonical_length (p:=p) h5 1)
    change ((2*m+1:ℕ):ℚ)=((p^1:ℕ):ℚ) at he
    push_cast at he
    unfold height;linear_combination he/2
  have hn : -(m:ℚ)=1/2-height m := by unfold height;ring
  change pos8star m s = _
  rw [positive_product .VIII m s (by omega)]
  simp only [pos8star,rising,←prod_pow,←prod_mul_distrib,←prod_div_distrib]
  apply prod_congr rfl;intro i hi
  have hil : (i:ℚ)<p := by exact_mod_cast (by have :=mem_range.mp hi;omega : i<p)
  have hpq : (5:ℚ)<p := by exact_mod_cast h5
  have hd : 2*(i:ℚ)+1-3*p≠0 := by linarith
  simp only [num,den,alpha,beta,e₁,e₂,neg_one_mul,hn,hH,slot8]
  have hf : (1/2-(p:ℚ)/2+i)*(1/2-5*((p:ℚ)/2)+i) =
      ((i:ℚ)+1/2-3*((p:ℚ)/2))^2*(1-(2*(p:ℚ)/(2*(i:ℚ)+1-3*p))^2) := by
    have hh := congrArg (fun a : ℚ => a^2) (div_mul_cancel₀ (2*(p:ℚ)) hd)
    linear_combination (norm:=ring_nf) hh/4
  rw [hf]
  ring

private theorem small_u {i : ℕ} (hi : i<p/2) : IsUnit (2*(i:R p)+1) := by
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using
    cast_unit hp.out (2*i+1) (by omega) (by omega)

omit hp in
private theorem pfl : (p:R p)^4=0 := by rw [←Nat.cast_pow];exact ZMod.natCast_self _

private theorem slot8_red {i : ℕ} (hi : i<p/2) :
    ∃ e : R p, Reduced p (slot8 p i) (1-4*(p:R p)^2*(2*(i:R p)+1)⁻¹^2+(p:R p)^3*e) := by
  let w := 2*(i:R p)+1
  let d := w - 3*(p:R p)
  let u := w⁻¹
  let v := d⁻¹
  have hw : IsUnit w := small_u hi
  have hu : w*u=1 := ZMod.mul_inv_of_unit _ hw
  have hd : IsUnit d := by
    have hn : IsNilpotent (-(3*(p:R p)*u)) := by
      refine ⟨4,?_⟩;rw [show -(3*(p:R p)*u)=(-3*u)*(p:R p) by ring,mul_pow,pfl,mul_zero]
    have he : d=w*(1+ -(3*(p:R p)*u)) := by
      dsimp [d];linear_combination (norm:=ring_nf) 3*(p:R p)*hu
    rw [he];exact hw.mul hn.isUnit_one_add
  have hv : d*v=1 := ZMod.mul_inv_of_unit _ hd
  have huv : v-u=3*(p:R p)*u*v := by dsimp only [d] at hv;linear_combination u*hv-v*hu
  have rd : Reduced p (2*(i:ℚ)+1-3*p) d := by
    convert Short.red_int (p:=p) (2*(i:ℤ)+1-3*p) using 1 <;> dsimp only [d,w] <;> push_cast <;> ring
  have rt := reduced_mul (Short.red_nat (p:=p) p) (Short.red_inv rd hd)
  have r2 := reduced_mul (Short.red_nat (p:=p) 2) rt
  have rs := reduced_mul r2 r2
  have rm := reduced_mul (Short.red_int (p:=p) (-1)) rs
  have H := (reduced_one (p:=p)).add hp.out rm
  refine ⟨-12*(v+u)*u*v,?_⟩
  convert H using 1
  · dsimp [slot8];ring
  · change 1-4*(p:R p)^2*u^2+(p:R p)^3*(-12*(v+u)*u*v) = _
    push_cast
    change _ = 1+-1*((2*((p:R p)*v))*(2*((p:R p)*v)))
    linear_combination (norm:=ring_nf) 4*(p:R p)^2*(v+u)*huv

private theorem prod8_red {s : ℕ} (hs : s≤p/2) :
    ∃ e : R p, Reduced p (∏ i ∈ range s,slot8 p i)
      (1-4*(p:R p)^2*oddSquareR p s+(p:R p)^3*e) := by
  induction s with
  | zero => exact ⟨0,by simpa [oddSquareR] using reduced_one (p:=p)⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih (by omega)
    obtain ⟨b,hb⟩ := slot8_red (p:=p) (i:=n) (by omega)
    refine ⟨a+b,?_⟩
    rw [prod_range_succ,show oddSquareR p (n+1) = oddSquareR p n+(2*(n:R p)+1)⁻¹^2 by
      simp only [oddSquareR,sum_range_succ]]
    convert reduced_mul ha hb using 1
    linear_combination (norm:=ring_nf)
      -(-4*oddSquareR p n+(p:R p)*a)*(-4*(2*(n:R p)+1)⁻¹^2+(p:R p)*b)*pfl (p:=p)

theorem star8_value (h5 : 5 < p) {i : ℕ} (hi : i<p/2) :
    Reduced p (pos8star (half p 1) (i+1))
      ((canonicalRow p .VIII).pos 1 (i+1) -
        6*(p:R p)^3*weight₀ p i*oddSquareR p (i+1)) := by
  let m := half p 1
  have him : i+1≤m := by simp only [m,half,pow_one];omega
  have n := canonical_length (p:=p) h5 1
  have ord := Orders.entry_off_order (p:=p) .VIII h5 (r:=1) n
    (k:=m+(i+1)) (by change m+(i+1)≤2*m;omega) (by change m+(i+1)≠m;omega)
  have H := reduce_nonneg (le_trans (by decide : (0:ℤ)≤1) ord)
  change Reduced p (entry .VIII m (m+(i+1))/entry .VIII m m) ((canonicalRow p .VIII).pos 1 (i+1)) at H
  obtain ⟨e,he⟩ := prod8_red (p:=p) (s:=i+1) hi
  obtain ⟨z,hz⟩ := posFirst .VIII h5 hi
  simp only [Short.paramA,Nat.cast_ofNat] at hz
  rw [factor8 h5 hi]
  convert reduced_mul H he using 1
  rw [hz]
  have h₂ : (2:R p)*2⁻¹=1 := ZMod.mul_inv_of_unit _ (by simpa using cast_unit hp.out 2 (by omega) (by omega))
  linear_combination (norm:=ring_nf)
    6*(p:R p)^3*weight₀ p i*oddSquareR p (i+1)*h₂ +
    (4*z*oddSquareR p (i+1) - 3*2⁻¹*weight₀ p i*e-(p:R p)*z*e)*pfl (p:=p)

theorem star8_residue (h5 : 5 < p) {s : ℕ} (hs : s≤p/2) :
    Reduced p (pos8star (half p 1) s) (rationalResidue p (pos8star (half p 1) s)) := by
  cases s with
  | zero => apply reduce_nonneg; simp [pos8star,rising]
  | succ i => exact reduce_nonneg (reduced_nonnegative (star8_value (p:=p) h5 hs))

theorem star8_dvd (h5 : 5 < p) {s : ℕ} (hs : s≤p/2) (hpos : 0<s) :
    (p:R p) ∣ rationalResidue p (pos8star (half p 1) s) := by
  cases s with
  | zero => omega
  | succ i =>
    rw [(star8_residue h5 hs).unique hp.out (star8_value h5 hs)]
    obtain ⟨z,hz⟩ := posFirst .VIII h5 hs
    rw [hz]
    refine ⟨(Short.paramA .VIII:R p)*2⁻¹*weight₀ p i+(p:R p)*z-6*(p:R p)^2*weight₀ p i*oddSquareR p (i+1),?_⟩
    ring

end Four.Tower.PrimePower.Balance
