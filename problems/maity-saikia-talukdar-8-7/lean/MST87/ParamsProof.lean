import MST87.Params
import MST87.MixedBridge

namespace MST87.Seven
variable {R : Type} [CommRing R]

private lemma unit_factor {r : R} (h : IsUnit r) (z : R) : ∃ a : R, z = r*a := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨↑u⁻¹*z, by rw [←mul_assoc, Units.mul_inv, one_mul]⟩

theorem params (red : PS →+* R) (hC : IsUnit (red base))
    (hD : IsUnit (red (stretch 3 (by decide) base))) : Nonempty (Params red) := by
  let t := stretch 3 (by decide)
  obtain ⟨a,pa⟩ := unit_factor hC (red (piece 1))
  obtain ⟨d,pd⟩ := unit_factor hC (red (piece 2))
  obtain ⟨b,pb⟩ := unit_factor hC (red (piece 4))
  obtain ⟨c,pc⟩ := unit_factor hD (red (t (piece 1)))
  obtain ⟨e,pe⟩ := unit_factor hD (red (t (piece 2)))
  obtain ⟨f,pf⟩ := unit_factor hD (red (t (piece 4)))
  have hprod : a*d*b=1 := by
    have h := congrArg red product
    simp only [map_mul,map_pow,pa,pd,pb] at h
    apply (hC.pow 3).mul_left_cancel
    linear_combination h
  have hprod' : c*e*f=1 := by
    have h := congrArg red (congrArg t product)
    simp only [map_mul,map_pow,pc,pe,pf] at h
    apply (hD.pow 3).mul_left_cancel
    change (red (t base))^3 * (c*e*f) = _ * 1
    linear_combination h
  have hclass : a+b^2+d^2*b=0 := by
    have h := congrArg red class_one
    simp only [map_add,map_mul,map_pow,pa,pd,pb,map_zero] at h
    apply (hC.pow 3).mul_left_cancel
    linear_combination h
  have hmix : (a*e)*(b*c)+(a*e)+1=0 := by
    have h := congrArg red mixed
    simp only [map_add,map_mul,map_pow,pa,pb,map_zero,show stretch 3 (by decide)=t by rfl,pc,pe] at h
    apply ((hC.mul hD).pow 2).mul_left_cancel
    unfold t at h
    linear_combination h
  have ha := isUnit_of_mul_isUnit_left (isUnit_of_mul_eq_one _ _ hprod)
  have hd := isUnit_of_mul_isUnit_right (isUnit_of_mul_eq_one _ _ hprod)
  have hc := isUnit_of_mul_isUnit_left (isUnit_of_mul_eq_one _ _ hprod')
  obtain ⟨k,hk⟩ := unit_factor hd (a^2)
  obtain ⟨x,hx⟩ := unit_factor hc (a^3)
  exact ⟨a,d,b,c,e,f,k,x,ha,hd,hc,(mul_comm _ _).trans hk.symm,(mul_comm _ _).trans hx.symm,
    hprod,hprod',hclass,hmix,pa,pd,pb,pc,pe,pf⟩

end MST87.Seven
