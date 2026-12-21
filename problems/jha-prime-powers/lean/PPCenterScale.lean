import PPScaleData
import PPCenterMoreUnit

namespace Four.Tower.Centre
open PrimePower Centered
variable {p : ℕ} [hp : Fact p.Prime]

theorem scale_pow (h5 : 5<p) (r a : ℕ) :
    ScaleBy p (((1/4:ℚ)^a)^(p^(r+2)-1)) (((1/4:ℚ)^a)^(p^(r+1)-1)) (-(a*(p:R p)^r)) := by
  let l := a*p^r
  have hc := c_large h5 l
  have u : IsUnit (c p^(p*l)) := hc ▸ step_unit _
  have red := Short.red_inv (p:=p) (redNat ((4^(p-1))^(p*l))) (by simpa [c,Nat.cast_pow] using u)
  refine ⟨(((4:ℚ)^(p-1))^(p*l))⁻¹,?_,?_⟩
  · rw [← show ((l:ℕ):R p)=(a:R p)*(p:R p)^r by simp [l],step_inv,← hc]
    simpa only [Nat.cast_ofNat,Nat.cast_pow,c] using red
  · have h : a*(p^(r+2)-1) = a*(p^(r+1)-1) + (p-1)*(p*l) := by
      apply Nat.cast_injective (R:=ℤ)
      push_cast [Nat.cast_sub (Nat.one_le_pow _ _ hp.out.pos), Nat.cast_sub hp.out.one_le]
      dsimp [l]
      push_cast
      ring
    rw [one_div, ← inv_pow, ← inv_pow]
    rw [← pow_mul, ←pow_mul, ←pow_mul, ←pow_add,h]

theorem center_formula7 (h5 : 5 < p) (r : ℕ) :
    entry .VII (half p r) (half p r)/(p:ℚ)^(2*r) =
      ((1/4:ℚ)^4)^(p^r-1)*E ((p:ℚ)^r) (p^r-1)^3*E ((p:ℚ)^r/2) (p^r-1)*E (-(p:ℚ)^r) (half p r) := by
  have e := center7 (half p r)
  have hn := canonical_length h5 r
  dsimp only at e
  rw [hn,show 2*half p r=p^r-1 by omega] at e
  simpa only [entry,rightSide,hn,Nat.cast_pow,show (1/4:ℚ)^4=1/256 by norm_num,
    show 2*r=r*2 by omega,pow_mul] using e

theorem center_formula9 (h5 : 5 < p) (r : ℕ) :
    entry .IX (half p r) (half p r)/(p:ℚ)^(2*r) =
      3*((1/4:ℚ)^5)^(p^r-1)*E ((p:ℚ)^r) (p^r-1)^3*E ((p:ℚ)^r/2) (p^r-1)*
        E (3*(p:ℚ)^r/2) (p^r-1) := by
  have e := center9 (half p r)
  have hn := canonical_length h5 r
  dsimp only at e
  rw [hn,show 2*half p r=p^r-1 by omega] at e
  simpa only [entry,rightSide,hn,Nat.cast_pow,show (1/4:ℚ)^5=1/1024 by norm_num,
    show 2*r=r*2 by omega,pow_mul] using e

theorem center_formula8 (h5 : 5 < p) (r : ℕ) :
    entry .VIII (half p r) (half p r)/(p:ℚ)^(2*r) =
      1/4*((1/4:ℚ)^8)^(p^r-1)*E ((p:ℚ)^r) (p^r-1)^3*E ((p:ℚ)^r/2) (p^r-1)*
        E (-(p:ℚ)^r) (half p r)^3 / (E ((p:ℚ)^r) (half p r))^2 := by
  have e := center8 (half p r)
  have hn := canonical_length h5 r
  dsimp only at e
  rw [hn,show 2*half p r=p^r-1 by omega] at e
  simp only [entry,leftSide,hn,show p^r-1-half p r=half p r by omega,
    show 2*r=r*2 by omega,pow_mul]
  rw [show (1 / 4:ℚ)^8=1/65536 by norm_num]
  push_cast at e
  linear_combination (norm := ring_nf) (1/4:ℚ)*e

def centerQ (p r : ℕ) (j : Kind) : ℚ :=
  entry j (half p r) (half p r)/(p:ℚ)^(2*r)

theorem central_scale (h5 : 5<p) (j : Kind) (r : ℕ) :
    ScaleBy p (centerQ p (r+2) j) (centerQ p (r+1) j)
      (-((Short.paramA j:R p)*(p:R p)^r)) := by
  have h1 := scale_E h5 r (reduced_one (p:=p))
  have h2 : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h2r : Reduced p (1/2:ℚ) (2:R p)⁻¹ := by simpa only [one_div,Nat.cast_ofNat] using invDen 2 h2
  have hhalf := scale_E h5 r h2r
  have hthree := scale_E h5 r (reduced_mul (redNat (p:=p) 3) h2r)
  have neg : Reduced p (-1) (-1) := by simpa using Short.red_int (p:=p) (-1)
  have hd := scale_D h5 r neg
  have he := scale_D h5 r (reduced_one (p:=p))
  simp only [one_mul,neg_one_mul,neg_neg] at h1 hd he
  simp only [show ∀ x:ℚ, 1/2*x = x/2 by intro x;ring] at hhalf
  simp only [Nat.cast_ofNat,show ∀ x:ℚ, 3*(1/2)*x=3*x/2 by intro x;ring] at hthree
  unfold centerQ
  cases j with
  | VII =>
    rw [center_formula7 h5,center_formula7 h5]
    convert (((scale_pow h5 r 4).mul (h1.pow 3)).mul hhalf).mul hd using 1
    norm_num [Short.paramA];ring
  | IX =>
    rw [center_formula9 h5,center_formula9 h5]
    convert ((((scale_same (p:=p) 3).mul (scale_pow h5 r 5)).mul (h1.pow 3)).mul hhalf).mul hthree using 1
    norm_num [Short.paramA]
  | VIII =>
    rw [center_formula8 h5,center_formula8 h5,div_eq_mul_inv,div_eq_mul_inv]
    convert ((((((scale_same (p:=p) (1/4)).mul (scale_pow h5 r 8)).mul (h1.pow 3)).mul hhalf).mul (hd.pow 3)).mul (he.pow 2).inv) using 1
    norm_num [Short.paramA];ring

private theorem center_red (j : Kind) (h5 : 5<p) (r : ℕ) :
    Reduced p (centerQ p r j) ((canonicalRow p j).center r) := by
  apply reduce_nonneg
  have hn := canonical_length h5 r
  have hv : p^r-1-half p r = half p r := by omega
  unfold half at hn hv
  cases j with
  | VII =>
    obtain ⟨e,he⟩ := center7_unit h5 r
    apply reduced_nonnegative (u:=1+(p:R p)*e)
    simpa only [centerQ,entry,rightSide,hn,half] using he
  | IX =>
    obtain ⟨e,he⟩ := center9_unit h5 r
    apply reduced_nonnegative (u:=3+(p:R p)*e)
    simpa only [centerQ,entry,rightSide,hn,half] using he
  | VIII =>
    obtain ⟨e,he⟩ := center8_unit h5 r
    apply reduced_nonnegative (u:=(4:R p)⁻¹+(p:R p)*e)
    simpa only [centerQ,entry,leftSide,hn,hv,half] using he

theorem canonical_scale (h5 : 5<p) (j : Kind) (r : ℕ) :
    (canonicalRow p j).center (r+2) * c p ^ (p*(Short.paramA j*p^r)) =
      (canonicalRow p j).center (r+1) := by
  obtain ⟨t,ht,hs⟩ := central_scale h5 j r
  have ru := center_red j h5 (r+2)
  rw [hs] at ru
  have h := ru.unique hp.out (reduced_mul (center_red j h5 (r+1)) ht)
  rw [h,c_large h5,Nat.cast_mul,Nat.cast_pow,mul_assoc, ←step_mul,neg_add_cancel]
  simp [unitStep]

end Four.Tower.Centre
