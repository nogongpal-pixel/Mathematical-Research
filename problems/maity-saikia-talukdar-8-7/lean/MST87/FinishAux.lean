import MST87.SevenAux

namespace MST87.Seven
open PowerSeries
noncomputable section

lemma upC7 : up C7 = base := by
  rw [C7,up,eta,map_mul,stretch_X,stretch_F _ _ _ (by decide),map_mul,map_pow,stretch_X,
    stretch_F _ _ _ (by decide),←pow_mul]
  rfl

lemma upD7 : up D7 = base3 := by
  rw [D7,up,eta3,map_mul,map_pow,stretch_X,stretch_F _ _ _ (by decide),map_mul,
    map_pow,map_pow,stretch_X,stretch_F _ _ _ (by decide),←pow_mul,←pow_mul,
    base3,base,map_mul,map_pow,stretch_X,stretch_F _ _ _ (by decide),←pow_mul]

lemma pick_up (f : PS) : pick 7 0 (up f) = f := by
  ext n
  rw [coeff_pick,Nat.add_zero,up,coeff_stretch,if_pos (dvd_mul_right _ _),
    Nat.mul_div_cancel_left n (by decide)]

lemma up_div (f : PS) (h : (4:PS) ∣ up f) : (4:PS) ∣ f := by
  obtain ⟨a,ha⟩ := h
  refine ⟨pick 7 0 a,?_⟩
  rw [← pick_up f,ha]
  exact pick_const_mul 7 0 a 4

theorem of_red_section (h : let C:=red base; let D:=red base3; let G:=red C7; let H:=red D7;
    red (proj 0 (eta^14*eta3^3)) =
      2*((C^2+C^8*D^6)*G^3+C^2*D^8*H+(C^5+C^2*D^9)*G^6+C^5*D^6)+C^14*D^3) : Needed := by
  unfold Needed
  apply up_div
  rw [map_sub,←red_zero,map_sub,sub_eq_zero]
  change red (pi0 _) = _
  rw [←proj_up]
  have e : up eta = C7 := rfl
  have f : up eta3 = D7 := rfl
  simp only [sectionRhs,rhs,map_add,map_mul,map_pow,map_ofNat,upC7,upD7,e,f]
  exact h

end
end MST87.Seven
