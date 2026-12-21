import PPFacts
import PPResidues
import PPCanonical
import Mathlib.RingTheory.Nilpotent.Basic

namespace Four.Tower.PrimePower.Short
open Four.Tower.Centered Finset
variable {p : ℕ} [hp : Fact p.Prime]
private theorem cast_unit (d : ℕ) (hd : ¬p ∣ d) : IsUnit (d : R p) :=
  (ZMod.isUnit_iff_coprime _ _).mpr ((hp.out.coprime_iff_not_dvd.mpr hd).symm.pow_right 4)

theorem red_int (n : ℤ) : Reduced p (n:ℚ) (n:R p) :=
  ⟨n,1,hp.out.not_dvd_one,by simp,by simp⟩
theorem red_nat (n : ℕ) : Reduced p (n:ℚ) (n:R p) := by
  simpa using red_int (p:=p) (n:ℤ)

private theorem rone : Reduced p 1 1 := by simpa using red_nat (p:=p) 1

private theorem red_pow {q : ℚ} {x : R p} (h : Reduced p q x) (n : ℕ) :
    Reduced p (q^n) (x^n) := by
  induction n with
  | zero => simpa using rone (p:=p)
  | succ n ih => simpa only [pow_succ] using reduced_mul ih h

private theorem red_prod {q : ℕ → ℚ} {x : ℕ → R p} (n : ℕ)
    (h : ∀ i < n, Reduced p (q i) (x i)) :
    Reduced p (∏ i ∈ range n, q i) (∏ i ∈ range n, x i) := by
  induction n with
  | zero => simpa using rone (p:=p)
  | succ n ih =>
    rw [prod_range_succ,prod_range_succ]
    exact reduced_mul (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem red_inv {q : ℚ} {x : R p} (h : Reduced p q x) (hu : IsUnit x) :
    Reduced p q⁻¹ x⁻¹ := by
  obtain ⟨n,d,hd,hr,hs⟩ := h
  have hnunit : IsUnit (n:R p) := hs ▸ hu.mul (cast_unit _ hd)
  have he : ¬p ∣ n.natAbs := by
    intro hf
    have hz : (p:ℤ) ∣ n := by simpa only [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] using hf
    have hnu := hnunit.map (ZMod.castHom (dvd_pow_self p (by decide : 4≠0)) (ZMod p))
    rw [map_intCast,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hz] at hnu
    exact not_isUnit_zero hnu
  have hnq : (n:ℚ) ≠ 0 := Int.cast_ne_zero.mpr (fun hh => he (by simp [hh]))
  have hq : q ≠ 0 := fun hh => hnq (by rw [← hr,hh,zero_mul])
  refine ⟨n.sign*(d:ℤ), n.natAbs, he, ?_, ?_⟩
  · rw [show (n.natAbs:ℚ)=(n.sign:ℚ)*n by
      rw [← Int.cast_mul, ← Int.cast_natCast, Int.sign_mul_self], ← hr]
    push_cast
    field_simp
  · rw [show (n.natAbs:R p)=(n.sign:R p)*n by
      rw [← Int.cast_mul, ← Int.cast_natCast, Int.sign_mul_self],hs]
    push_cast
    linear_combination (norm := ring_nf) -(n.sign:R p)*d*(ZMod.mul_inv_of_unit _ hu)

omit hp in
private theorem nil_factor (x : R p) : IsUnit (1+(p:R p)*x) := by
  apply IsNilpotent.isUnit_one_add
  exact ⟨4, by rw [mul_pow, ← Nat.cast_pow,ZMod.natCast_self,zero_mul]⟩

omit hp in
private theorem uf_unit (j z : R p) (i : ℕ) : IsUnit (unitFactor j z i) := by
  convert nil_factor ((j+(p:R p)*z)*((i:R p)+1)⁻¹) using 1
  unfold unitFactor
  ring


omit hp in
private theorem prodUnit (j z : R p) (n : ℕ) : IsUnit (∏ t ∈ range n, unitFactor j z t) := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ]; exact ih.mul (uf_unit j z n)

private theorem red_even {x : ℚ} {j z : R p} (hx : Reduced p x ((p:R p)*j+(p:R p)^2*z))
    {i : ℕ} (hi : i+1 < p) : Reduced p (evenTerm x i) (unitFactor j z i) := by
  have hd := red_nat (p:=p) (i+1)
  have hu := cast_unit (p:=p) (i+1) (Nat.not_dvd_of_pos_of_lt (by omega) hi)
  simp only [Nat.cast_succ] at hd hu
  exact (rone.add hp.out (reduced_mul hx (red_inv hd hu)))

private theorem red_odd {x : ℚ} {j t : R p} (hx : Reduced p (2*x) (2*(p:R p)*j+(p:R p)^2*t))
    {i : ℕ} (hi : 2*i+1 < p) : Reduced p (oddTerm x i) (oddFactor j t i) := by
  have hd := red_nat (p:=p) (2*i+1)
  have hu := cast_unit (p:=p) (2*i+1) (Nat.not_dvd_of_pos_of_lt (by omega) hi)
  push_cast at hd hu
  convert (rone.add hp.out (reduced_mul hx (red_inv hd hu))) using 1
  unfold oddTerm
  have hh : (i:ℚ)+1/2 ≠ 0 := by positivity
  field_simp

private theorem red_short {j : Kind} {m k : ℕ} {x : ℚ} {J z t u v : R p} (hk : k < p/2)
    (hA : Reduced p (x+alpha j*height m) ((p:R p)*J+(p:R p)^2*z))
    (hB : Reduced p (2*(x-beta j*height m)) (2*(p:R p)*J+(p:R p)^2*t))
    (hE : Reduced p (x+e₁ j*height m) ((p:R p)*J+(p:R p)^2*u))
    (hF : Reduced p (x+e₂ j*height m) ((p:R p)*J+(p:R p)^2*v)) :
    Reduced p (shortFactors j m x k) (blockProd J z t u v v k) := by
  have rA := red_prod (n:=k) (fun i hi => red_even hA (i:=i) (by omega))
  have rB := red_prod (n:=k+1) (fun i hi => red_odd hB (i:=i) (by omega))
  have rE := red_prod (n:=k+1) (fun i hi => red_even hE (i:=i) (by omega))
  have rF := red_prod (n:=k+1) (fun i hi => red_even hF (i:=i) (by omega))
  have rd := red_inv (reduced_mul rE (red_pow rF 2)) ((prodUnit J u (k+1)).mul ((prodUnit J v (k+1)).pow 2))
  have res := reduced_mul rA (reduced_mul (red_pow rB 2) rd)
  unfold shortFactors blockTerm blockProd
  simp only [div_eq_mul_inv,prod_mul_distrib,prod_inv_distrib,prod_pow]
  convert res using 1
  simp only [sq, mul_assoc]

private theorem red_weight (h5 : 5 < p) {k : ℕ} (hk : k < p/2) :
    Reduced p (a (k+1)^2 / ((k:ℚ)+1)) (weight₀ p k) := by
  have hu := cast_unit (p:=p) 4 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have r4 := red_inv (red_nat (p:=p) 4) hu
  simp only [Nat.cast_ofNat] at r4 hu
  have ra := reduced_mul (red_nat (p:=p) ((2*(k+1)).choose (k+1))) (red_pow r4 (k+1))
  have hd := red_inv (red_nat (p:=p) (k+1))
    (cast_unit (p:=p) _ (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
  simp only [Nat.cast_succ] at hd
  have h4 : ((4:R p)⁻¹)^(k+1) = ((4:R p)^(k+1))⁻¹ := by
    apply (hu.pow (k+1)).mul_left_cancel
    rw [← mul_pow,ZMod.mul_inv_of_unit _ hu,one_pow,ZMod.mul_inv_of_unit _ (hu.pow _)]
  rw [a_eq]
  simpa only [bin, one_div,div_eq_mul_inv, weight₀,h4,one_mul] using reduced_mul (red_pow ra 2) hd


def paramA : Kind → ℕ | .IX => 5 | _ => 3
def paramB : Kind → ℤ | .VIII => 3 | _ => 1
def paramE : Kind → ℤ | .IX => 1 | _ => -1
def paramF : Kind → ℤ | .VIII => -1 | _ => 1

/-- The exact product field in ProductData for each of the three canonical rows. -/
theorem canonical_products (h5 : 5 < p) (kind : Kind) (r j : ℕ) (hj : j ≤ half p (r+1)) :
    ∃ z t u v w' : R p, ((paramA kind*p^r : ℕ):R p) = 2*z ∧
      ∀ i < p/2, (canonicalRow p kind).pos (r+2) (p*j+(i+1)) =
        (canonicalRow p kind).pos (r+2) (p*j) * ((p:R p)*j+(p:R p)^2*z) *
          (weight₀ p i * blockProd j z t u v w' i) := by
  let m := half p (r+2)
  let x := p*j
  let coeff (d : ℤ) : R p := d*(p:R p)^r*(2:R p)⁻¹
  have h2 := cast_unit (p:=p) 2 (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  simp only [Nat.cast_ofNat] at h2
  have r2 := red_inv (red_nat (p:=p) 2) h2
  have rp := red_nat (p:=p) p
  have rj := red_nat (p:=p) j
  have hlen := canonical_length (p:=p) h5 (r+2)
  have he : height m = (p:ℚ)^2 * ((p:ℚ)^r/2) := by
    change 2*m+1=_ at hlen
    have hq := congrArg (fun n : ℕ => (n:ℚ)) hlen
    change ((2*m+1:ℕ):ℚ)=((p^(r+2):ℕ):ℚ) at hq
    push_cast at hq
    unfold height
    rw [pow_add] at hq
    linear_combination hq / 2
  have param (l d : ℤ) :
      Reduced p ((l:ℚ)*(x:ℚ)+d*height m)
        ((l:R p)*(p:R p)*j+(p:R p)^2*coeff d) := by
    rw [he]
    unfold x coeff
    convert (reduced_mul (red_int l) (reduced_mul rp rj)).add hp.out
      (reduced_mul (red_int d) (reduced_mul (red_pow rp 2)
        (reduced_mul (red_pow rp r) r2))) using 1 <;> push_cast <;> ring
  let z := coeff (paramA kind)
  let t := coeff (-2*paramB kind)
  let u := coeff (paramE kind)
  let v := coeff (paramF kind)
  have ha : ((paramA kind:ℕ):ℚ)=alpha kind := by cases kind <;> norm_num [paramA,alpha]
  have hb : ((paramB kind:ℤ):ℚ)=beta kind := by cases kind <;> norm_num [paramB,beta]
  have hE : ((paramE kind:ℤ):ℚ)=e₁ kind := by cases kind <;> norm_num [paramE,e₁]
  have hF : ((paramF kind:ℤ):ℚ)=e₂ kind := by cases kind <;> norm_num [paramF,e₂]
  have rA : Reduced p ((x:ℚ)+alpha kind*height m) ((p:R p)*j+(p:R p)^2*z) := by
    simpa only [Int.cast_one,one_mul,Int.cast_natCast,ha,z] using param 1 (paramA kind)
  have rB : Reduced p (2*((x:ℚ)-beta kind*height m)) (2*(p:R p)*j+(p:R p)^2*t) := by
    have hh := param 2 (-2*paramB kind)
    simp only [Int.cast_ofNat,Int.cast_mul,Int.cast_neg,hb] at hh
    convert hh using 1
    ring
  have rE : Reduced p ((x:ℚ)+e₁ kind*height m) ((p:R p)*j+(p:R p)^2*u) := by
    simpa only [Int.cast_one,one_mul,hE,u] using param 1 (paramE kind)
  have rF : Reduced p ((x:ℚ)+e₂ kind*height m) ((p:R p)*j+(p:R p)^2*v) := by
    simpa only [Int.cast_one,one_mul,hF,v] using param 1 (paramF kind)
  refine ⟨z,t,u,v,v,?_,?_⟩
  · dsimp only [z,coeff]
    push_cast
    linear_combination -(paramA kind:R p)*(p:R p)^r*ZMod.mul_inv_of_unit _ h2

  intro i hi
  have hm := split_half hp.out h5 (r+1)
  change m = p*half p (r+1)+p/2 at hm
  have hjb := Nat.mul_le_mul_left p hj
  have bound : x+(i+1) ≤ m := by dsimp only [x]; omega
  have hc := entry_ne kind m m (by omega)
  have hx := entry_ne kind m (m+x) (by omega)
  have baseord : 0 ≤ padicValRat p (entry kind m (m+x)/entry kind m m) := by
    by_cases hz : x=0
    · simp [hz,hc]
    · apply le_trans (by decide : (0:ℤ) ≤ 1)
      exact Orders.entry_off_order kind h5 (r:=r+2) hlen (by omega) (by omega)
  have rom := reduced_mul (reduce_nonneg baseord) (reduced_mul rA
    (reduced_mul (red_weight h5 hi) (red_short hi rA rB rE rF)))
  have rs : Reduced p (entry kind m (m+(x+(i+1)))/entry kind m m)
      (rationalResidue p (entry kind m (m+x)/entry kind m m) *
        (((p:R p)*j+(p:R p)^2*z) * (weight₀ p i * blockProd j z t u v v i))) := by
    convert rom using 1
    have qq := positive_factor_at kind m x i bound
    field_simp at qq ⊢
    linear_combination qq
  have rr := (reduce_nonneg (reduced_nonnegative rs)).unique hp.out rs
  simpa only [canonicalRow,m,x,mul_assoc] using rr
/-- Reduction of the first factor in the short-block identity. -/
theorem weight_reduction (h5 : 5<p) {k : ℕ} (hk : k<p/2) :
    Reduced p (a (k+1)^2 / ((k:ℚ)+1)) (weight₀ p k) := red_weight h5 hk

end Four.Tower.PrimePower.Short
