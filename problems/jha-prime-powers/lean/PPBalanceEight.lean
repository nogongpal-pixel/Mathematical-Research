import PPBalanceEightStar
import PPShort
import PPLeading
noncomputable section
namespace Four.Tower.PrimePower.Balance.Eight
open Centered Centre Finset
variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
private theorem p4 : (p:R p)^4=0 := by rw [← Nat.cast_pow,ZMod.natCast_self]

private theorem smallUnit {d : ℕ} (hd : 0<d) (hlen : d<p) : IsUnit (d:R p) :=
  (ZMod.isUnit_iff_coprime _ _).mpr
    ((hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd hlen)).symm.pow_right 4)


private def y (m i : ℕ) := -(height m) / ((i:ℚ)+1)
private def factor (Y : ℚ) (c d f : ℕ) := 1+Y^2*((c:ℚ)+d*Y)/(1+f*Y)
private def weight (m s c d f : ℕ) := ∏ i ∈ range s, factor (y m i) c d f
private theorem neg_excludes (m s i : ℕ) (hs:s≤m) (hi:i<s) {k : ℚ} (hk : 1≤k) :
    1 + k * (-(height m)/((i:ℚ)+1)) ≠ 0 := by
  have hbound : (i:ℚ)+1 ≤ m := by exact_mod_cast (show i+1≤m by omega)
  have hpos : 0 < height m := by unfold height;positivity
  intro he
  field_simp at he
  unfold height at *
  nlinarith [mul_nonneg (sub_nonneg.mpr hk) hpos.le]

private theorem neg_E (m s : ℕ) (hs:s≤m) {k:ℚ} (hk:1≤k) : E (k*(-height m)) s ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i hi
  convert neg_excludes m s i hs (mem_range.mp hi) hk using 1;ring

private theorem weights (m s : ℕ) (hs:s≤m) :
    weight m s 3 1 3 = (E (-height m) s)^3 / E (-3*height m) s ∧
    weight m s 1 0 2 = (E (-height m) s)^2 / E (-2*height m) s := by
  constructor <;> simp only [weight,factor,y,E,←prod_pow,←prod_div_distrib] <;>
    apply prod_congr rfl <;> intro i hi
  all_goals
    have h₃ := neg_excludes m s i hs (mem_range.mp hi) (k:=3) (by norm_num)
    have h₂ := neg_excludes m s i hs (mem_range.mp hi) (k:=2) (by norm_num)
    have hj : (i:ℚ)+1 ≠ 0 := by positivity
    push_cast
    field_simp at h₃ h₂ ⊢; ring_nf at *; first | rfl | grind

private theorem F_weights (m s : ℕ) (hs:s≤m) :
    F8 m s 0=pos8star m s * weight m s 3 1 3 ∧
    F8 m s (-height m)=pos8star m s * weight m s 1 0 2 := by
  obtain ⟨a,b⟩ := weights m s hs
  rw [a,b,pos8star]
  have qr (x : ℚ) : rising (1+x) s=fac s*E x s := by rw [add_comm,rise_factor]
  have fne : fac s ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h₁ : E (-height m) s ≠ 0 := by simpa using neg_E m s hs (k:=1) (by norm_num)
  have h₂ : E (-2*height m) s ≠ 0 := by simpa using neg_E m s hs (k:=2) (by norm_num)
  have h₃ : E (-3*height m) s ≠ 0 := by simpa using neg_E m s hs (k:=3) (by norm_num)
  simp only [F8]
  rw [show 1-3*height m- -height m = 1+(-2*height m) by ring]
  simp only [sub_zero,add_zero,
    show 1-3*height m=1+(-3*height m) by ring,show 1-height m=1+(-height m) by ring,qr]
  rw [show rising 1 s = fac s by simpa [E] using qr 0]
  constructor <;> field_simp

private def u (p i : ℕ) : R p := -((2*(i+1):ℕ):R p)⁻¹
private theorem first (h5 : 5<p) {i : ℕ} (hi : i<p/2) (c d f : ℕ) :
    ∃ e : R p, Reduced p (factor (y (half p 1) i) c d f)
       (1+(c:R p)*(p:R p)^2*(u p i)^2+(p:R p)^3*e) := by
  have ho := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
  have len := canonical_length (p:=p) h5 1
  have hq := congrArg (fun n : ℕ => (n:ℚ)) len
  change ((2*half p 1+1:ℕ):ℚ)=((p^1:ℕ):ℚ) at hq
  push_cast at hq
  have hh : height (half p 1)=(p:ℚ)/2 := by unfold height; linear_combination hq/2
  let Y := y (half p 1) i
  let U := u p i
  have ry : Reduced p Y ((p:R p)*U) := by
    have v := reduced_mul (Short.red_int (p:=p) (-1))
      (reduced_mul (Short.red_nat p) (Short.red_inv (Short.red_nat (p:=p) (2*(i+1)))
        (smallUnit (p:=p) (by omega) (by omega))))
    convert v using 1
    · dsimp only [Y,y];rw [hh];push_cast;field_simp
    · dsimp [U,u];push_cast;ring
  have one : Reduced p 1 1 := by simpa using Short.red_nat (p:=p) 1
  have den := one.add hp.out (reduced_mul (Short.red_nat f) ry)
  have unit : IsUnit (1+(f:R p)*((p:R p)*U)) := by
    apply IsNilpotent.isUnit_one_add
    refine ⟨4,?_⟩
    rw [mul_pow,mul_pow,p4,zero_mul,mul_zero]
  have num := (Short.red_nat (p:=p) c).add hp.out (reduced_mul (Short.red_nat d) ry)
  have tr := one.add hp.out (reduced_mul (reduced_mul (reduced_mul ry ry) num) (Short.red_inv den unit))
  refine ⟨((d:R p)-(c:R p)*f)*U^3*(1+(f:R p)*((p:R p)*U))⁻¹,?_⟩
  convert tr using 1
  · dsimp only [factor,Y];ring
  · dsimp only [U] at *
    linear_combination (norm:=ring_nf) -(c:R p)*(p:R p)^2*(u p i)^2*(ZMod.mul_inv_of_unit _ unit)

private theorem sumWeight (h5 : 5<p) {s : ℕ} (hs : s≤p/2) (c d f : ℕ) :
    ∃ e : R p, Reduced p (weight (half p 1) s c d f)
      (1+(c:R p)*(p:R p)^2*(∑ i ∈ range s, (u p i)^2)+(p:R p)^3*e) := by
  induction s with
  | zero => exact ⟨0, by simpa [weight] using Short.red_nat (p:=p) 1⟩
  | succ s ih =>
    obtain ⟨a,ha⟩ := ih (by omega)
    obtain ⟨b,hb⟩ := first h5 (i:=s) (by omega) c d f
    let W := ∑ i ∈ range s,(u p i)^2
    refine ⟨a+b+(p:R p)*((c:R p)*W+(p:R p)*a)*((c:R p)*(u p s)^2+(p:R p)*b),?_⟩
    simp only [weight,prod_range_succ,sum_range_succ]
    convert reduced_mul ha hb using 1
    dsimp only [W];ring

theorem positive8_average_of_reduced (h5 : 5<p)
    (hred : ∀ s≤p/2, Reduced p (pos8star (half p 1) s) (rationalResidue p (pos8star (half p 1) s)))
    (hdiv : ∀ s≤p/2, 0<s → (p:R p) ∣ rationalResidue p (pos8star (half p 1) s)) :
    let m := half p 1
    Reduced p ((∑ s ∈ range (p/2+1), (-F8 m s 0 + 3*F8 m s (-height m)))/2)
      (∑ s ∈ range (p/2+1), rationalResidue p (pos8star m s)) := by
  let m := half p 1
  change Reduced p _ _
  have hm : m=p/2 := by simp [m,half]
  have per (s : ℕ) (hs : s≤p/2) :
      Reduced p (-F8 m s 0 + 3*F8 m s (-height m)) (2*rationalResidue p (pos8star m s)) := by
    have hre : s≤m := by simpa [hm] using hs
    obtain ⟨f,g⟩ := F_weights m s hre
    rw [f,g,show -(pos8star m s*weight m s 3 1 3)+3*(pos8star m s*weight m s 1 0 2)=
      pos8star m s*(((-1:ℤ):ℚ)*weight m s 3 1 3+(3:ℚ)*weight m s 1 0 2) by push_cast;ring]
    rcases Nat.eq_zero_or_pos s with rfl | hsp
    · simpa only [weight,prod_range_zero,mul_one,neg_one_mul,Int.cast_neg,Int.cast_one,
        show -(1:ℚ)+3=2 by norm_num,mul_comm (pos8star m 0)] using
        reduced_mul (Short.red_nat (p:=p) 2) (hred 0 hs)
    · have hd := hred s hs
      obtain ⟨t,ht⟩ := hdiv s hs hsp
      obtain ⟨a,ha⟩ := sumWeight h5 hs 3 1 3
      obtain ⟨b,hb⟩ := sumWeight h5 hs 1 0 2
      have mix := (reduced_mul (Short.red_int (p:=p) (-1)) ha).add hp.out
        (reduced_mul (Short.red_nat (p:=p) 3) hb)
      convert reduced_mul hd mix using 1
      rw [ht]
      push_cast
      linear_combination (norm := ring_nf) t*(a-3*b)*p4 (p:=p)
  have summ := PrimePower.reduce_sum (s:=range (p/2+1)) (fun s hs => per s (by have := mem_range.mp hs;omega))
  have h2 := smallUnit (p:=p) (d:=2) (by omega) (by omega)
  have inv := Short.red_inv (Short.red_nat (p:=p) 2) h2
  simp only [Nat.cast_ofNat] at h2 inv
  convert reduced_mul summ inv using 1
  rw [←mul_sum]
  dsimp only [m]
  linear_combination (norm := ring_nf) -(∑ s ∈ range (p/2+1),rationalResidue p (pos8star (half p 1) s))*ZMod.mul_inv_of_unit _ h2

end Four.Tower.PrimePower.Balance.Eight

