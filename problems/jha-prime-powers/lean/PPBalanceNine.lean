import PPBalanceNineDef
import PPShort
import PPLeading
noncomputable section
namespace Four.Tower.PrimePower.Balance.Nine
open Centered Centre Finset
variable {p : ℕ} [hp : Fact p.Prime]
def pos (m s : ℕ) := entry .IX m (m+s)/entry .IX m m
private theorem pos_rising (m s : ℕ) (hs : s≤m) :
    pos m s = rising (-(m:ℚ)) s^2 * rising (5*height m) s /
      (rising (1+height m) s)^3 := by
  rw [pos,positive_product _ _ _ hs]
  simp only [num,den,alpha,beta,e₁,e₂,one_mul,div_eq_mul_inv,prod_mul_distrib,
    prod_inv_distrib,prod_pow,rising]
  rw [show (fun t : ℕ => (t:ℚ)+(2:ℚ)⁻¹-height m) = (fun t : ℕ => -(m:ℚ)+t) by funext t; unfold height; ring]
  simp only [add_assoc,add_comm,mul_comm] <;> ring

private theorem epositive (q : ℚ) (s : ℕ) (hq : 0 ≤ q) : E q s ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  positivity

omit hp in
private theorem p4 : (p:R p)^4=0 := by rw [← Nat.cast_pow,ZMod.natCast_self]

private theorem smallUnit {d : ℕ} (hd : 0<d) (hlen : d<p) : IsUnit (d:R p) :=
  (ZMod.isUnit_iff_coprime _ _).mpr
    ((hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd hlen)).symm.pow_right 4)

private theorem ruone : Reduced p 1 1 := by simpa using Short.red_nat (p:=p) 1

private def y (m i : ℕ) := height m / ((i:ℚ)+1)
private def factor (Y : ℚ) (c d f : ℕ) := 1+Y^2*((c:ℚ)+d*Y)/(1+f*Y)
private def weight (m s c d f : ℕ) := ∏ i ∈ range s, factor (y m i) c d f
private theorem weights (m s : ℕ) :
    weight m s 3 1 3 = (E (height m) s)^3 / E (3*height m) s ∧
    weight m s 1 0 2 = (E (height m) s)^2 / E (2*height m) s := by
  have hh : 0<height m := by unfold height;positivity
  constructor <;> simp only [weight,factor,y,E,←prod_pow,←prod_div_distrib] <;>
    apply prod_congr rfl <;> intro i hi <;>
    have hj : 0 < (i:ℚ)+1 := by positivity
  all_goals push_cast
  all_goals field_simp <;> ring

private theorem F_weights (m s : ℕ) (hs : s≤m) :
    F9 m s 0 = pos m s * weight m s 3 1 3 ∧
    F9 m s (height m) = pos m s * weight m s 1 0 2 := by
  obtain ⟨w₀,w₁⟩ := weights m s
  rw [w₀,w₁,pos_rising m s hs]
  have qr (x : ℚ) : rising (1+x) s=fac s*E x s := by rw [add_comm,rise_factor]
  have fne : fac s ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hh : 0 ≤ height m := by unfold height;positivity
  have h1 := epositive (height m) s hh
  have h2 := epositive (2*height m) s (by positivity)
  have h3 := epositive (3*height m) s (by positivity)
  simp only [F9, sub_zero, show 1+3*height m-height m=1+2*height m by ring, add_zero,qr]
  rw [show rising 1 s = fac s by simpa [E] using qr 0]
  constructor <;> field_simp

private def u (p i : ℕ) : R p := ((2*(i+1):ℕ):R p)⁻¹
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
    convert reduced_mul (Short.red_nat p) (Short.red_inv (Short.red_nat (p:=p) (2*(i+1)))
      (smallUnit (p:=p) (by omega) (by omega))) using 1
    dsimp only [Y,y];rw [hh];push_cast;field_simp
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

theorem positive_average (h5 : 5<p) :
    let m := half p 1
    Reduced p ((∑ s ∈ range (p/2+1), (-F9 m s 0 + 3*F9 m s (height m)))/2)
      (∑ s ∈ range (p/2+1), (canonicalRow p .IX).pos 1 s) := by
  let m := half p 1
  change Reduced p _ _
  have hm : m=p/2 := by simp [m,half]
  have n := canonical_length (p:=p) h5 1
  have per (s : ℕ) (hs : s≤p/2) :
      Reduced p (-F9 m s 0 + 3*F9 m s (height m)) (2*(canonicalRow p .IX).pos 1 s) := by
    have hre : s≤m := by simpa [hm] using hs
    obtain ⟨f,g⟩ := F_weights m s hre
    rw [f,g,show -(pos m s*weight m s 3 1 3)+3*(pos m s*weight m s 1 0 2)=
      pos m s*(((-1:ℤ):ℚ)*weight m s 3 1 3+(3:ℚ)*weight m s 1 0 2) by push_cast;ring]
    rcases Nat.eq_zero_or_pos s with rfl | hsp
    · simp [weight,pos,entry_ne .IX m m (by omega),(canonical_origin (p:=p) .IX 1).1]
      norm_num
      exact Short.red_nat (p:=p) 2
    · have ord := Orders.entry_off_order (p:=p) .IX h5 (r:=1) n
        (k:=m+s) (by change m+s ≤ 2*m; omega) (by change m+s ≠ m;omega)
      have hd := reduce_nonneg (le_trans (by decide : (0:ℤ)≤1) ord)
      have hne := div_ne_zero (entry_ne .IX m (m+s) (by omega)) (entry_ne .IX m m (by omega))
      obtain ⟨t,ht⟩ := reduce_order (k:=1) hne ord
      obtain ⟨a,ha⟩ := sumWeight h5 hs 3 1 3
      obtain ⟨b,hb⟩ := sumWeight h5 hs 1 0 2
      change Reduced p (pos m s) ((canonicalRow p .IX).pos 1 s) at hd
      change (canonicalRow p .IX).pos 1 s = (p:R p)^1*t at ht
      have mix := (reduced_mul (Short.red_int (p:=p) (-1)) ha).add hp.out
        (reduced_mul (Short.red_nat (p:=p) 3) hb)
      convert reduced_mul hd mix using 1
      rw [ht,pow_one]
      push_cast
      linear_combination (norm := ring_nf) t*(a-3*b)*p4 (p:=p)
  have summ := PrimePower.reduce_sum (s:=range (p/2+1)) (fun s hs => per s (by have := mem_range.mp hs;omega))
  have h2 := smallUnit (p:=p) (d:=2) (by omega) (by omega)
  have inv := Short.red_inv (Short.red_nat (p:=p) 2) h2
  simp only [Nat.cast_ofNat] at h2 inv
  convert reduced_mul summ inv using 1
  rw [←mul_sum]
  linear_combination (norm := ring_nf) -(∑ s ∈ range (p/2+1),(canonicalRow p .IX).pos 1 s)*ZMod.mul_inv_of_unit _ h2

end Four.Tower.PrimePower.Balance.Nine

