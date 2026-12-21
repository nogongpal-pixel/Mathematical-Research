import PPCenterCube
namespace Four.Tower.Centre
open Finset PrimePower Centered
variable {p : ℕ} [hp : Fact p.Prime]

theorem E_pos_exp (h5 : 5<p) : ExpRes p (E (p:ℚ) (p/2)) (-1) := by
  have h := Ek_res (n:=p/2) (by omega) (reduced_one (p:=p))
  rw [one_mul] at h
  refine ⟨_,h,(Ek_model h5 _ 1).trans ?_⟩
  obtain ⟨u,hu⟩ := lehmer_half h5
  obtain ⟨v,hv⟩ := half_square_zero h5
  change hsq p (p/2) = _ at hv
  rw [show harmonic p (p/2)=(p:R p)^2*u-logApprox p by linear_combination hu, hv]
  refine ⟨u+(2:R p)⁻¹*((p:R p)^3*u^2-2*(p:R p)*u*logApprox p-v),?_⟩
  unfold exp2; ring

theorem ExpRes.inv {a : ℚ} {k : R p} (h5 : 5<p) (h : ExpRes p a k) : ExpRes p a⁻¹ (-k) := by
  obtain ⟨x,hx,he⟩ := h
  have hu : IsUnit x := by
    obtain ⟨u,hu⟩ := he
    rw [hu, exp2, show 1+(p:R p)*k*logApprox p+(p:R p)^2*(k*logApprox p)^2*2⁻¹+
      (p:R p)^3*u = 1+(p:R p)*(k*logApprox p+p*(k*logApprox p)^2*2⁻¹+p^2*u) by ring]
    apply IsNilpotent.isUnit_one_add
    exact ⟨4,by rw [mul_pow,←Nat.cast_pow, ZMod.natCast_self,zero_mul]⟩
  have hr : Close3 (exp2 p (-k)) (exp2 p (-k)) := ⟨0,by ring⟩
  obtain ⟨u,hu'⟩ := (he.mul hr).trans (exp2_add h5 _ _)
  rw [add_neg_cancel, show exp2 p 0=1 by simp [exp2]] at hu'
  refine ⟨x⁻¹, Short.red_inv hx hu, -u*x⁻¹,?_⟩
  linear_combination -(x⁻¹)*hu'+(exp2 p (-k))*(ZMod.mul_inv_of_unit _ hu)

private theorem Ehalf_full (h5 : 5<p) :
    ExpRes p (E ((p:ℚ)/2) (p-1)) 0 ∧ ExpRes p (E (3*(p:ℚ)/2) (p-1)) 0 := by
  have hr : Reduced p (1/2:ℚ) (2:R p)⁻¹ := by
    simpa [one_div] using invDen (p:=p) 2 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  refine ⟨?_,?_⟩
  · convert E_full_exp h5 hr using 1; ring
  · convert E_full_exp h5 (reduced_mul (redNat (p:=p) 3) hr) using 1;push_cast;ring

theorem center9_base_modcube (h5 : 5<p) :
    ∃ e : R p, (canonicalRow p .IX).center 1 = 3*exp2 p (-5)+(p:R p)^3*e := by
  have c0 := center_formula9 h5 1
  have cc := (reciprocal_c h5).pow h5 5
  obtain ⟨f1,f3⟩ := Ehalf_full h5
  obtain ⟨x,hx,e,he⟩ := ((cc.mul h5 ((E_full_exp h5 (reduced_one (p:=p))).pow h5 3)).mul h5 f1).mul h5 f3
  have red : Reduced p (centerQ p 1 .IX) (3*x) := by
    change Reduced p (entry _ _ _ / _) _
    rw [c0]
    simp only [pow_one]
    convert reduced_mul (redNat (p:=p) 3) hx using 1
    · push_cast
      simp only [one_mul]
      rw [reciprocal_pow_comm]
      ring
  have val := (reduce_nonneg (reduced_nonnegative red)).unique hp.out red
  refine ⟨3*e,?_⟩
  change rationalResidue p (centerQ p 1 .IX) = _
  rw [val,he]
  norm_num
  ring

theorem center8_base_modcube (h5 : 5<p) :
    ∃ e : R p, (canonicalRow p .VIII).center 1 = (4:R p)⁻¹*exp2 p (-3)+(p:R p)^3*e := by
  have c0 := center_formula8 h5 1
  have cc := (reciprocal_c h5).pow h5 8
  have h1 := E_full_exp h5 (reduced_one (p:=p))
  have f1 := (Ehalf_full h5).1
  have dm := (E_neg_exp h5).pow h5 3
  have dp := ((E_pos_exp h5).pow h5 2).inv h5
  obtain ⟨x,hx,e,he⟩ := ((((cc.mul h5 (h1.pow h5 3)).mul h5 f1).mul h5 dm).mul h5 dp)
  have red : Reduced p (centerQ p 1 .VIII) ((4:R p)⁻¹*x) := by
    change Reduced p (entry _ _ _ / _) _
    rw [c0]
    simp only [pow_one,half]
    have h4r := invDen (p:=p) 4 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    convert reduced_mul h4r hx using 1
    · push_cast
      simp only [one_mul]
      rw [reciprocal_pow_comm,one_div]
      ring
  have val := (reduce_nonneg (reduced_nonnegative red)).unique hp.out red
  refine ⟨(4:R p)⁻¹*e,?_⟩
  change rationalResidue p (centerQ p 1 .VIII) = _
  rw [val,he]
  norm_num
  ring
end Four.Tower.Centre
