import PPShort
import PPAux
import PPCenterUnit

namespace Four.Tower.PrimePower
open Centered Centre Finset
variable {p : ℕ} [hp : Fact p.Prime]

private theorem small_unit {d : ℕ} (hd : 0 < d) (hlt : d < p) : IsUnit (d:R p) :=
  (ZMod.isUnit_iff_coprime _ _).mpr
    ((hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd hlt)).symm.pow_right 4)

private theorem unitFirst {d : ℕ} (h₁ : 0 < d) (h₂ : d < p) (z : ℤ) :
    UnitOne p (1+(p:ℚ)*(z/d)) := by
  refine ⟨(z:R p)*(d:R p)⁻¹,?_⟩
  exact reduced_one.add hp.out (reduced_mul (Short.red_nat p)
    (reduced_mul (Short.red_int z) (Short.red_inv (Short.red_nat d) (small_unit h₁ h₂))))

private theorem unitProd (n : ℕ) {f : ℕ → ℚ} (hu : ∀ i < n, UnitOne p (f i)) :
    UnitOne p (∏ i ∈ range n,f i) := by
  induction n with
  | zero => simpa using uone (p:=p)
  | succ n ih =>
    rw [prod_range_succ]
    exact (ih (fun i hi => hu i (by omega))).mul (hu n (by omega))

private theorem stepUnit (kind : Kind) {k : ℕ} (hk : k < p/2) (h5 : 5<p) :
    UnitOne p (shortFactors kind (half p 1) 0 k) := by
  have hh : height (half p 1)=(p:ℚ)/2 := by
    have hlen := canonical_length (p:=p) h5 1
    rw [pow_one] at hlen
    have he := congrArg (fun x : ℕ => (x:ℚ)) hlen
    change ((2*half p 1+1:ℕ):ℚ)=(p:ℚ) at he
    push_cast at he
    unfold height
    linear_combination he/2
  have ev (d : ℤ) (i : ℕ) (hi : i≤k) :
      UnitOne p (evenTerm ((d:ℚ)*height (half p 1)) i) := by
    convert unitFirst (p:=p) (d:=2*(i+1)) (by omega) (by have ho := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega)); omega) d using 1
    rw [hh]
    unfold evenTerm
    push_cast
    field_simp
  have od (d : ℤ) (i : ℕ) (hi : i≤k) :
      UnitOne p (oddTerm ((d:ℚ)*height (half p 1)) i) := by
    convert unitFirst (p:=p) (d:=2*i+1) (by omega) (by omega) d using 1
    rw [hh]
    unfold oddTerm
    push_cast
    field_simp
  have hA (i : ℕ) (hi : i<k) := ev (Short.paramA kind) i hi.le
  have hE (i : ℕ) (hi : i<k+1) := ev (Short.paramE kind) i (by omega)
  have hF (i : ℕ) (hi : i<k+1) := ev (Short.paramF kind) i (by omega)
  have hO (i : ℕ) (hi : i<k+1) := od (-Short.paramB kind) i (by omega)
  have u := (unitProd _ hA).mul (unitProd _ fun i hi =>
      ((hO i hi).pow 2).mul (((hE i hi).mul ((hF i hi).pow 2)).inv))
  cases kind <;> simpa only [shortFactors,blockTerm,zero_add,zero_sub,div_eq_mul_inv,
    alpha,beta,e₁,e₂,Short.paramA,Short.paramB,Short.paramE,Short.paramF,Int.cast_natCast,
    Nat.cast_ofNat,Int.cast_ofNat,Int.cast_neg,Int.cast_one,neg_mul] using u

theorem posFirst (kind : Kind) (h5 : 5<p) {i : ℕ} (hi : i<p/2) :
    ∃ e : R p, (canonicalRow p kind).pos 1 (i+1) =
      (Short.paramA kind:R p)*(p:R p)*(2:R p)⁻¹*weight₀ p i+(p:R p)^2*e := by
  let m := half p 1
  have hmi : i+1 ≤ m := by simp only [m,half,pow_one]; omega
  have hm : height m=(p:ℚ)/2 := by
    have he := congrArg (fun t : ℕ => (t:ℚ)) (canonical_length (p:=p) h5 1)
    change ((2*m+1:ℕ):ℚ)=((p^1:ℕ):ℚ) at he
    push_cast at he
    unfold height
    linear_combination he/2
  have h2 := small_unit (p:=p) (d:=2) (by omega) (by omega)
  have rh := reduced_mul (Short.red_nat p) (Short.red_inv (Short.red_nat (p:=p) 2) h2)
  have ha : ((Short.paramA kind:ℕ):ℚ)=alpha kind := by cases kind <;> norm_num [Short.paramA,alpha]
  have r := reduced_mul (Short.red_nat (p:=p) (Short.paramA kind)) rh
  obtain ⟨δ,hd⟩ := stepUnit kind hi h5
  have rr := reduced_mul (reduced_mul r (Short.weight_reduction h5 hi)) hd
  let E := (Short.paramA kind:R p)*((2:R p)⁻¹)*weight₀ p i*δ
  refine ⟨E,?_⟩
  have h : Reduced p (entry kind m (m+(i+1))/entry kind m m)
      ((Short.paramA kind:R p)*(p:R p)*(2:R p)⁻¹*weight₀ p i+(p:R p)^2*E) := by
    rw [positive_factor kind m i hmi,hm]
    convert rr using 1
    · rw [ha]
      change _ = _ * shortFactors kind m 0 i
      ring
    · dsimp only [E]
      push_cast
      ring
  exact (reduce_nonneg (reduced_nonnegative h)).unique hp.out h

/-- At the first prime level the positive bulk contributes exactly the
logarithmic first-order term, modulo the square of p. -/
theorem positive_bulk_first (kind : Kind) (h5 : 5<p) :
    ∃ e : R p, ∑ s ∈ range (p/2+1), (canonicalRow p kind).pos 1 s =
      1+(Short.paramA kind:R p)*(p:R p)*logApprox p+(p:R p)^2*e := by
  let a : R p := Short.paramA kind
  let v (i : ℕ) := (canonicalRow p kind).pos 1 (i+1) - a*(p:R p)*2⁻¹*weight₀ p i
  have dvd : (p:R p)^2 ∣ ∑ i ∈ range (p/2), v i := by
    apply dvd_sum
    intro i hi
    obtain ⟨e,he⟩ := posFirst kind h5 (mem_range.mp hi)
    use e
    dsimp [v,a]
    rw [he]
    ring
  obtain ⟨e,he⟩ := dvd
  dsimp only [v] at he
  rw [sum_sub_distrib,← mul_sum] at he
  obtain ⟨c,hc⟩ := weighted_sum_first (p:=p) h5
  have h2 := small_unit (p:=p) (d:=2) (by omega) (by omega)
  simp only [Nat.cast_ofNat] at h2
  refine ⟨e+a*(p:R p)*2⁻¹*c,?_⟩
  rw [sum_range_succ', (canonical_origin (p:=p) kind 1).1]
  change _ = 1+a*(p:R p)*logApprox p+_
  linear_combination he + (a*(p:R p)*2⁻¹)*hc +
    (a*(p:R p)*logApprox p)*ZMod.mul_inv_of_unit _ h2

end Four.Tower.PrimePower
