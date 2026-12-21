import PPHarmFull
namespace Four.Tower.Centre
open Finset PrimePower Centered
variable {p : ℕ} [hp : Fact p.Prime]

def Close3 (x y : R p) := ∃ e : R p, x=y+(p:R p)^3*e

omit hp in
theorem Close3.trans {x y z : R p} (h : Close3 x y) (k : Close3 y z) : Close3 x z := by
  obtain ⟨u,rfl⟩ := h; obtain ⟨v,rfl⟩ := k
  exact ⟨v+u,by ring⟩

omit hp in
theorem Close3.mul {x y z w : R p} (h : Close3 x y) (k : Close3 z w) : Close3 (x*z) (y*w) := by
  obtain ⟨u,rfl⟩ := h; obtain ⟨v,rfl⟩ := k
  exact ⟨y*v+w*u+(p:R p)^3*u*v,by ring⟩

def exp2 (p : ℕ) (k : R p) := 1+(p:R p)*k*logApprox p+(p:R p)^2*(k*logApprox p)^2*(2:R p)⁻¹

lemma h2inv (h5 : 5<p) : (2:R p)*2⁻¹=1 := by
  have hu := (ZMod.isUnit_iff_coprime 2 (p^4)).mpr ((hp.out.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2<p))).symm.pow_right 4)
  exact ZMod.mul_inv_of_unit _ (by exact_mod_cast hu)

theorem exp2_add (h5 : 5<p) (x y : R p) : Close3 (exp2 p x*exp2 p y) (exp2 p (x+y)) := by
  let b:=logApprox p
  let v := (2:R p)⁻¹
  refine ⟨b^3*x*y*(x+y)*v+(p:R p)*b^4*x^2*y^2*v^2,?_⟩
  unfold exp2; dsimp [b,v]
  linear_combination -(p:R p)^2*x*y*(logApprox p)^2*h2inv h5

def ExpRes (p : ℕ) (q : ℚ) (k : R p) := ∃ x : R p, Reduced p q x ∧ Close3 x (exp2 p k)

theorem ExpRes.mul {a b : ℚ} {x y : R p} (h5 : 5<p) (h : ExpRes p a x) (k : ExpRes p b y) :
    ExpRes p (a*b) (x+y) := by
  obtain ⟨v,hv,cv⟩ := h; obtain ⟨w,hw,cw⟩ := k
  exact ⟨v*w, reduced_mul hv hw, (cv.mul cw).trans (exp2_add h5 _ _)⟩

theorem ExpRes.pow {a : ℚ} {x : R p} (h5 : 5<p) (h : ExpRes p a x) (n : ℕ) :
    ExpRes p (a^n) (n*x) := by
  induction n with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_mul]
    exact ⟨1,reduced_one,0,by simp [exp2]⟩
  | succ n ih =>
    simpa only [pow_succ,Nat.cast_succ,add_mul,one_mul] using ih.mul h5 h

theorem Ek_res {n : ℕ} (hn : n<p) {b : ℚ} {k : R p} (hb : Reduced p b k) :
    Reduced p (E (b*p) n) (∏ i ∈ range n, (1+(p:R p)*k*((i:R p)+1)⁻¹)) := by
  apply redProd
  intro i hi
  have hd := invDen (p:=p) (i+1) (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  convert Reduced.add hp.out reduced_one (reduced_mul (reduced_mul hb (redNat p)) hd) using 1 <;> push_cast <;> ring

theorem Ek_model (h5 : 5<p) (n : ℕ) (k : R p) :
    Close3 (∏ i ∈ range n, (1+(p:R p)*k*((i:R p)+1)⁻¹))
      (1+(p:R p)*k*harmonic p n+(p:R p)^2*k^2*(2:R p)⁻¹*((harmonic p n)^2-hsq p n)) := by
  induction n with
  | zero => exact ⟨0,by simp [harmonic,hsq]⟩
  | succ n ih =>
    obtain ⟨e,he⟩ := ih
    let t := ((n:R p)+1)⁻¹
    have hs : hsq p (n+1)=hsq p n+t^2 := sum_range_succ _ _
    have hr : harmonic p (n+1)=harmonic p n+t := sum_range_succ _ _
    refine ⟨e*(1+(p:R p)*k*t)+k^3*t*(2:R p)⁻¹*((harmonic p n)^2-hsq p n),?_⟩
    rw [prod_range_succ,he,hs,hr]
    change _*(1+(p:R p)*k*t)=_
    linear_combination -(p:R p)^2*k^2*(harmonic p n)*t*h2inv h5

theorem E_full_exp (h5 : 5<p) {b : ℚ} {k : R p} (hb : Reduced p b k) :
    ExpRes p (E (b*p) (p-1)) 0 := by
  refine ⟨_,Ek_res (by omega) hb,(Ek_model h5 _ k).trans ?_⟩
  obtain ⟨u,hu⟩ := full_harm_zero h5
  obtain ⟨v,hv⟩ := full_square_zero h5
  change hsq p (p-1) = _ at hv
  rw [hu,hv]
  refine ⟨k*u+k^2*(2:R p)⁻¹*((p:R p)^3*u^2-v),?_⟩
  unfold exp2; ring

theorem E_neg_exp (h5 : 5<p) : ExpRes p (E (-(p:ℚ)) (p/2)) 1 := by
  have neg : Reduced p (-1:ℚ) (-1:R p) := by simpa using Short.red_int (p:=p) (-1)
  have h := Ek_res (n:=p/2) (by omega) neg
  rw [neg_one_mul] at h
  refine ⟨_,h,(Ek_model h5 _ (-1)).trans ?_⟩
  obtain ⟨u,hu⟩ := lehmer_half h5
  obtain ⟨v,hv⟩ := half_square_zero h5
  change hsq p (p/2) = _ at hv
  rw [show harmonic p (p/2)=(p:R p)^2*u-logApprox p by linear_combination hu, hv]
  refine ⟨-u+(2:R p)⁻¹*((p:R p)^3*u^2-2*(p:R p)*u*logApprox p-v),?_⟩
  unfold exp2; ring

theorem reciprocal_c (h5 : 5<p) : ExpRes p (((4:ℚ)^(p-1))⁻¹) (-1) := by
  obtain ⟨u,g,e,hu,hg,he⟩ := explicit_exp hp.out h5
  have hv : u=(logApprox p)^2*(2:R p)⁻¹ := by
    linear_combination -(2:R p)⁻¹*hu - u*(h2inv h5)
  rw [hv] at he
  have cx : Close3 (c p) (exp2 p 1) := ⟨e,by simpa [exp2,mul_assoc] using he⟩
  have cr : Close3 (exp2 p (-1)) (exp2 p (-1)) := ⟨0,by ring⟩
  obtain ⟨w,hw⟩ := (cx.mul cr).trans (exp2_add h5 _ _)
  simp only [add_neg_cancel,exp2,zero_mul,mul_zero,add_zero,zero_pow,ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true] at hw
  have h4 : ¬p ∣ 4 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have cc : IsUnit (c p) := ((ZMod.isUnit_iff_coprime 4 (p^4)).mpr
    ((hp.out.coprime_iff_not_dvd.mpr h4).symm.pow_right _)).pow _
  have rc := Short.red_inv (redNat (p:=p) (4^(p-1))) (by simpa [c] using cc)
  refine ⟨(c p)⁻¹,by simpa [c] using rc, -w*(c p)⁻¹,?_⟩
  unfold exp2
  linear_combination -(c p)⁻¹*hw +
    (1 + (p:R p)*(-1)*logApprox p + (p:R p)^2*((-1:R p)*logApprox p)^2*(2:R p)⁻¹) *
      (ZMod.mul_inv_of_unit _ cc)

lemma reciprocal_pow_comm (q : ℚ) (a b : ℕ) : ((1/q)^a)^b = ((q^b)⁻¹)^a := by
  simp only [one_div,inv_pow,← pow_mul]; rw [Nat.mul_comm]

theorem center7_base_modcube (h5 : 5<p) :
    ∃ e : R p, (canonicalRow p .VII).center 1 =
      1-3*(p:R p)*logApprox p+9*(2:R p)⁻¹*(p:R p)^2*(logApprox p)^2+(p:R p)^3*e := by
  have cf := center_formula7 h5 1
  have cc := (reciprocal_c h5).pow h5 4
  have rhalf : Reduced p (1/2:ℚ) (2:R p)⁻¹ := by
    simpa [one_div] using invDen (p:=p) 2 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have rr := (((cc.mul h5 ((E_full_exp h5 (reduced_one (p:=p))).pow h5 3)).mul h5 (E_full_exp h5 rhalf)).mul h5
    (E_neg_exp h5))
  obtain ⟨x,hx,e,he⟩ := rr
  have red : Reduced p (centerQ p 1 .VII) x := by
    change Reduced p (entry _ _ _ / _) x
    rw [cf]
    simp only [pow_one,half] at *
    convert hx using 1
    simp only [reciprocal_pow_comm,one_mul,show (1/2:ℚ)*p=p/2 by ring]
  have val := (reduce_nonneg (reduced_nonnegative red)).unique hp.out red
  refine ⟨e,?_⟩
  change rationalResidue p (centerQ p 1 .VII) = _
  rw [val,he,exp2]
  push_cast
  ring

end Four.Tower.Centre
