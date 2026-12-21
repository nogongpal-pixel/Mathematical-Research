import PPOddScale

noncomputable section
namespace Four.Tower.PrimePower
open Centre Centered Finset
variable {p : ℕ} [hp : Fact p.Prime]

private def Same (p : ℕ) (high low : ℚ) := ∃ z : ℚ, Reduced p z 1 ∧ high=low*z
private theorem Same.mul {a b c d : ℚ} (h : Same p a b) (h' : Same p c d) :
    Same p (a*c) (b*d) := by
  obtain ⟨z,hz,ha⟩ := h
  obtain ⟨w,hw,hc⟩ := h'
  exact ⟨z*w,by simpa using reduced_mul hz hw,by rw [ha,hc]; ring⟩
private theorem Same.sq {a b : ℚ} (h : Same p a b) : Same p (a^2) (b^2) := by
  simpa only [pow_two] using h.mul h
private theorem Same.inv {a b : ℚ} (h : Same p a b) : Same p a⁻¹ b⁻¹ := by
  obtain ⟨z,hz,ha⟩ := h
  exact ⟨z⁻¹,by simpa using Short.red_inv hz isUnit_one,by rw [ha,mul_inv_rev];ring⟩

private theorem levels (h5 : 5<p) (r : ℕ) (d : ℤ) :
    ∃ c : ℚ, (∃ k : R p, Reduced p c k) ∧
      (d:ℚ)*height (half p (r+2))=(p:ℚ)^2*c ∧
      (d:ℚ)*height (half p (r+1))=(p:ℚ)*c := by
  have h2 := (ZMod.isUnit_iff_coprime 2 (p^4)).mpr
    ((hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm.pow_right 4)
  have hh n : height (half p n) = (p:ℚ)^n/2 := by
    have e := congrArg (fun n : ℕ => (n:ℚ)) (canonical_length h5 n)
    change ((2*half p n +1:ℕ):ℚ)=((p^n:ℕ):ℚ) at e
    push_cast at e
    unfold height
    linear_combination e/2
  have rp := Short.red_nat (p:=p) (p^r)
  rw [Nat.cast_pow, Nat.cast_pow] at rp
  refine ⟨d*(p:ℚ)^r*(2:ℚ)⁻¹,⟨_,
    reduced_mul (reduced_mul (Short.red_int d) rp) (Short.red_inv (Short.red_nat (p:=p) 2) h2)⟩,?_⟩

  rw [hh,hh, pow_add, pow_succ]
  constructor <;> ring

private theorem E_ne (m j : ℕ) (hj : j ≤ m) (d : ℤ) (hd : d ≠ 0) :
    E ((d:ℚ)*height m) j ≠ 0 := by
  unfold E
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  have h₁ : (i:ℚ)+1 ≤ m := by exact_mod_cast (show i+1 ≤ m by have := mem_range.mp hi; omega)
  have hpos : 0 < height m := by unfold height; positivity
  have hi0 : 0 < (i:ℚ)+1 := by positivity
  by_cases hd0 : d < 0
  · have hd' : (d:ℚ) ≤ -1 := by exact_mod_cast (show d ≤ -1 by omega)
    have hmul := mul_le_mul_of_nonneg_right hd' hpos.le
    intro hz
    field_simp at hz
    unfold height at hmul hz
    linarith
  · have hd' : 0 < (d:ℚ) := by exact_mod_cast (show 0<d by omega)
    positivity

private theorem scales_even (h5 : 5<p) (r : ℕ) {j : ℕ} (hj : 0<j) (d : ℤ) :
    Same p (E ((d:ℚ)*height (half p (r+2))) (p*j)) (E ((d:ℚ)*height (half p (r+1))) j) ∧
    Same p (E ((d:ℚ)*height (half p (r+2))) (p*j-1)) (E ((d:ℚ)*height (half p (r+1))) (j-1)) := by
  obtain ⟨c,⟨k,hc⟩,hi,lo⟩ := levels h5 r d
  rw [hi,lo]
  exact ⟨even_full_scale h5 hc j,even_truncated_scale h5 hc hj⟩

private def O (x : ℚ) (s : ℕ) := ∏ t ∈ range s, oddTerm x t
private theorem scales_odd (h5 : 5<p) (r : ℕ) {j : ℕ} (hj : j ≤ half p (r+1))
    (d : ℤ) (hd : d≠0) :
    Same p (O ((d:ℚ)*height (half p (r+2))) (p*j)) (O ((d:ℚ)*height (half p (r+1))) j) := by
  obtain ⟨c,⟨k,hc⟩,hi,lo⟩ := levels h5 r d
  rw [hi,lo]
  apply odd_full_scale h5 hc j
  rw [←lo]
  exact E_ne _ _ hj _ hd

private theorem pos_parts (kind : Kind) (m k : ℕ) :
    shortFactors kind m 0 k =
      E (alpha kind*height m) k * (O (-(beta kind*height m)) (k+1))^2 *
        (E (e₁ kind*height m) (k+1) * (E (e₂ kind*height m) (k+1))^2)⁻¹ := by
  simp only [shortFactors,blockTerm,zero_add,zero_sub,div_eq_mul_inv,prod_mul_distrib,
    prod_inv_distrib,prod_pow,E,O,evenTerm]
  ring

private theorem neg_parts (kind : Kind) (m k : ℕ) :
    negativeFactors kind m k =
      E (-(e₁ kind*height m)) k * (E (-(e₂ kind*height m)) k)^2 *
        (E (-(alpha kind*height m)) (k+1) * (O (beta kind*height m) (k+1))^2)⁻¹ := by
  simp only [negativeFactors,negativeTerm,prod_inv_distrib,prod_mul_distrib,prod_pow,E,O,evenTerm]

theorem positive_factors_scale (h5 : 5<p) (kind : Kind) (r j : ℕ)
    (hj : 0 < j) (hb : j ≤ half p (r+1)) :
    ∃ z : ℚ, Reduced p z 1 ∧ shortFactors kind (half p (r+2)) 0 (p*j-1) =
      shortFactors kind (half p (r+1)) 0 (j-1)*z := by
  change Same p _ _
  rw [pos_parts,pos_parts]
  have hpj : p*j-1+1=p*j := by have := Nat.mul_pos hp.out.pos hj; omega
  rw [hpj,show j-1+1=j by omega]
  have hA := (scales_even h5 r hj (Short.paramA kind)).2
  have hO := scales_odd h5 r hb (-Short.paramB kind) (by cases kind <;> norm_num [Short.paramB])
  have hE := (scales_even h5 r hj (Short.paramE kind)).1
  have hF := (scales_even h5 r hj (Short.paramF kind)).1
  have s := ((hA.mul hO.sq).mul (hE.mul hF.sq).inv)
  cases kind <;> simpa only [alpha,beta,e₁,e₂,Short.paramA,Short.paramB,Short.paramE,Short.paramF,
    Int.cast_natCast,Int.cast_neg,Int.cast_one,Int.cast_ofNat,Nat.cast_ofNat,neg_mul] using s

theorem negative_factors_scale (h5 : 5<p) (kind : Kind) (r j : ℕ)
    (hj : 0 < j) (hb : j ≤ half p (r+1)) :
    ∃ z : ℚ, Reduced p z 1 ∧ negativeFactors kind (half p (r+2)) (p*j-1) =
      negativeFactors kind (half p (r+1)) (j-1)*z := by
  change Same p _ _
  rw [neg_parts,neg_parts]
  have hpj : p*j-1+1=p*j := by have := Nat.mul_pos hp.out.pos hj; omega
  rw [hpj,show j-1+1=j by omega]
  have hA := (scales_even h5 r hj (-(Short.paramA kind:ℤ))).1
  have hO := scales_odd h5 r hb (Short.paramB kind) (by cases kind <;> norm_num [Short.paramB])
  have hE := (scales_even h5 r hj (-Short.paramE kind)).2
  have hF := (scales_even h5 r hj (-Short.paramF kind)).2
  have s := (hE.mul hF.sq).mul (hA.mul hO.sq).inv
  cases kind <;> simpa only [alpha,beta,e₁,e₂,Short.paramA,Short.paramB,Short.paramE,Short.paramF,
    Int.cast_natCast,Int.cast_neg,Int.cast_one,Int.cast_ofNat,Nat.cast_ofNat,neg_mul] using s

end Four.Tower.PrimePower
