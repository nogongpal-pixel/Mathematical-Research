import PPShort
import PPCenter
import PPLeading
noncomputable section
namespace Four.Tower.PrimePower.Balance
open Finset Centered Centre
variable {p : ℕ} [hp : Fact p.Prime]

def F (m s : ℕ) (v : ℚ) :=
  rising (-(m:ℚ)) s ^2 * rising (3*height m) s /
    (fac s * rising (1+v) s * rising (1+height m-v) s)

def pos (m s : ℕ) := entry .VII m (m+s)/entry .VII m m

private theorem pos_rising (m s : ℕ) (hs : s≤m) :
    pos m s = rising (-(m:ℚ)) s^2 * rising (3*height m) s /
      (rising (1-height m) s * (rising (1+height m) s)^2) := by
  rw [pos,positive_product _ _ _ hs]
  simp only [num,den,alpha,beta,e₁,e₂,one_mul,neg_one_mul,div_eq_mul_inv,prod_mul_distrib,
    prod_inv_distrib,prod_pow,rising]
  rw [show (fun t : ℕ => (t:ℚ)+(2:ℚ)⁻¹-height m) = (fun t : ℕ => -(m:ℚ)+t) by funext t; unfold height; ring]
  simp only [sub_eq_add_neg]
  simp only [add_assoc,add_comm,mul_comm]

private theorem epositive (q : ℚ) (s : ℕ) (hq : 0 ≤ q) : E q s ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  positivity

private theorem enegative (m s : ℕ) (hs : s ≤ m) : E (-(height m)) s ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  have h : (i:ℚ)+1 ≤ m := by exact_mod_cast (show i+1 ≤ m by have := mem_range.mp hi; omega)
  intro he
  change 1+ -(height m)/((i:ℚ)+1)=0 at he
  field_simp at he
  unfold height at he
  linarith

private def y (m i : ℕ) : ℚ := height m/((i:ℚ)+1)
private def wminus (m s : ℕ) := ∏ i ∈ range s, (1-y m i ^2)
private def wplus (m s : ℕ) := ∏ i ∈ range s, (1+y m i ^2/(1+2*y m i))


private theorem weights (m s : ℕ) :
    wminus m s = E (-height m) s * E (height m) s ∧
    wplus m s = (E (height m) s)^2 / E (2*height m) s := by
  constructor
  · simp only [wminus,y,E,←prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    ring
  · simp only [wplus,y,E,←prod_pow,←prod_div_distrib]
    apply prod_congr rfl
    intro i _
    have h : 0 < height m := by unfold height; positivity
    have hi : 0 < (i:ℚ)+1 := by positivity
    have h1 : 1+2*(height m/((i:ℚ)+1)) ≠ 0 := by positivity
    have h2 : 1+2*height m/((i:ℚ)+1) ≠ 0 := by positivity
    field_simp; ring

private theorem F_weights (m s : ℕ) (hs : s≤m) :
    F m s 0 = pos m s * wminus m s ∧ F m s (-height m) = pos m s * wplus m s := by
  obtain ⟨w₀,w₁⟩ := weights m s
  rw [w₀,w₁,pos_rising m s hs]
  have qr (x : ℚ) : rising (1+x) s=fac s*E x s := by rw [add_comm,rise_factor]
  have fne : fac s ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hp0 : 0 ≤ height m := by unfold height; positivity
  have hp := epositive (height m) s hp0
  have hn := enegative m s hs
  have h2 := epositive (2*height m) s (by positivity)
  simp only [F,sub_eq_add_neg,neg_zero,add_zero,neg_neg,
    show 1+height m+height m = 1+2*height m by ring,qr]
  rw [show rising 1 s = fac s by simpa [E] using qr 0]
  constructor <;> field_simp


omit hp in
private theorem p4 : (p:R p)^4=0 := by rw [← Nat.cast_pow,ZMod.natCast_self]

private theorem smallUnit {d : ℕ} (hd : 0<d) (hlen : d<p) : IsUnit (d:R p) :=
  (ZMod.isUnit_iff_coprime _ _).mpr
    ((hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd hlen)).symm.pow_right 4)

private theorem ruone : Reduced p 1 1 := by simpa using Short.red_nat (p:=p) 1

private theorem pair_first (h5 : 5<p) (i : ℕ) (hi : i<p/2) :
    ∃ a e : R p, Reduced p (1-y (half p 1) i^2) (1-(p:R p)^2*a) ∧
      Reduced p (1+y (half p 1) i^2/(1+2*y (half p 1) i)) (1+(p:R p)^2*a+(p:R p)^3*e) := by
  have ho := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
  have hlen := canonical_length (p:=p) h5 1
  have hq := congrArg (fun n : ℕ => (n:ℚ)) hlen
  change ((2*half p 1+1:ℕ):ℚ)=((p^1:ℕ):ℚ) at hq
  push_cast at hq
  have hh : height (half p 1)=(p:ℚ)/2 := by unfold height; linear_combination hq/2
  let d : ℕ := 2*(i+1)
  let u := (d:R p)⁻¹
  let Y := y (half p 1) i
  have rY : Reduced p Y ((p:R p)*u) := by
    convert reduced_mul (Short.red_nat p) (Short.red_inv (Short.red_nat (p:=p) d)
      (smallUnit (p:=p) (d:=d) (by dsimp [d];omega) (by dsimp [d];omega))) using 1
    dsimp only [Y,y,d]
    rw [hh]
    push_cast
    field_simp
  have rs := reduced_mul rY rY
  have rm := reduced_mul (Short.red_int (p:=p) (-1)) rs
  have rt := reduced_mul (Short.red_nat (p:=p) 2) rY
  have rd := ruone.add hp.out rt
  have hu : IsUnit (1+2*((p:R p)*u)) := by
    apply IsNilpotent.isUnit_one_add
    refine ⟨4,?_⟩
    rw [mul_pow,mul_pow,p4,zero_mul,mul_zero]
  have ri := Short.red_inv rd hu
  have hp' := ruone.add hp.out (reduced_mul rs ri)
  refine ⟨u^2,-2*u^3*(1+2*((p:R p)*u))⁻¹,?_,?_⟩
  · convert ruone.add hp.out rm using 1 <;> push_cast <;> (try dsimp only [Y]) <;> ring
  · convert hp' using 1
    · dsimp only [Y]; push_cast; ring
    · push_cast
      linear_combination -(p:R p)^2*u^2*ZMod.mul_inv_of_unit _ hu

private theorem pair_reduces (h5 : 5<p) {s : ℕ} (hs : s≤p/2) :
    ∃ a e : R p, Reduced p (wminus (half p 1) s) (1-(p:R p)^2*a) ∧
      Reduced p (wplus (half p 1) s) (1+(p:R p)^2*a+(p:R p)^3*e) := by
  induction s with
  | zero =>
    exact ⟨0,0,by simpa [wminus] using ruone (p:=p),by simpa [wplus] using ruone (p:=p)⟩
  | succ s ih =>
    obtain ⟨a,e,hm,hp'⟩ := ih (by omega)
    obtain ⟨b,f,hl,hr⟩ := pair_first h5 s (by omega)
    refine ⟨a+b,e+f+(p:R p)*(a+(p:R p)*e)*(b+(p:R p)*f),?_,?_⟩
    · rw [wminus,prod_range_succ]
      convert reduced_mul hm hl using 1
      linear_combination -a*b*p4 (p:=p)
    · rw [wplus,prod_range_succ]
      convert reduced_mul hp' hr using 1
      ring


/-- At the prime level, averaging two balanced terminating sums gives the
entire positive half of the original factorial row modulo p⁴. -/
theorem positive_average (h5 : 5<p) :
    let m := half p 1
    Reduced p ((∑ s ∈ range (p/2+1), (F m s 0 + F m s (-height m)))/2)
      (∑ s ∈ range (p/2+1), (canonicalRow p .VII).pos 1 s) := by
  let m := half p 1
  change Reduced p _ _
  have hm : m=p/2 := by simp [m,half]
  have n := canonical_length (p:=p) h5 1
  have per (s : ℕ) (hs : s≤p/2) :
      Reduced p (F m s 0 + F m s (-height m)) (2*(canonicalRow p .VII).pos 1 s) := by
    have hre : s≤m := by simpa [hm] using hs
    obtain ⟨f,g⟩ := F_weights m s hre
    rw [f,g,←mul_add]
    rcases Nat.eq_zero_or_pos s with rfl | hsp
    · simp only [wminus,wplus,prod_range_zero, pos,Nat.add_zero,
        div_self (entry_ne .VII m m (by omega)),one_mul,
        (canonical_origin (p:=p) .VII 1).1, mul_one,one_add_one_eq_two]
      simpa using Short.red_nat (p:=p) 2
    · have ord := Orders.entry_off_order (p:=p) .VII h5 (r:=1) n
        (k:=m+s) (by change m+s ≤ 2*m; omega) (by change m+s ≠ m;omega)
      have hd := reduce_nonneg (le_trans (by decide : (0:ℤ)≤1) ord)
      have hne := div_ne_zero (entry_ne .VII m (m+s) (by omega)) (entry_ne .VII m m (by omega))
      obtain ⟨t,ht⟩ := reduce_order (k:=1) hne ord
      obtain ⟨a,e,h₀,h₁⟩ := pair_reduces h5 (s:=s) hs
      change Reduced p (pos m s) ((canonicalRow p .VII).pos 1 s) at hd
      change (canonicalRow p .VII).pos 1 s = (p:R p)^1*t at ht
      convert reduced_mul hd (h₀.add hp.out h₁) using 1
      rw [ht,pow_one]
      linear_combination (norm := ring_nf) -t*e*p4 (p:=p)
  have summ := PrimePower.reduce_sum (s:=range (p/2+1)) (fun s hs => per s (by have := mem_range.mp hs;omega))
  have h2 := smallUnit (p:=p) (d:=2) (by omega) (by omega)
  have inv := Short.red_inv (Short.red_nat (p:=p) 2) h2
  simp only [Nat.cast_ofNat] at h2 inv
  convert reduced_mul summ inv using 1
  rw [←mul_sum]
  linear_combination (norm := ring_nf) -(∑ s ∈ range (p/2+1),(canonicalRow p .VII).pos 1 s)*ZMod.mul_inv_of_unit _ h2

end Four.Tower.PrimePower.Balance

