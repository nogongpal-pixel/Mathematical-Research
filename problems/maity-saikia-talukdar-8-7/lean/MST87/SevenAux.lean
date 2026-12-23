import MST87.LocFour
import MST87.Pairing7
import MST87.SevenNorm

namespace MST87.Seven
open PowerSeries
noncomputable section

def base3 : PS := stretch 3 (by decide) base

lemma stretch3_eta : stretch 3 (by decide) eta = eta3 := by
  rw [eta,map_mul,stretch_X,stretch_F _ _ _ (by decide)]
  rfl

lemma stretch3_C7 : stretch 3 (by decide) C7 = D7 := by
  rw [C7,D7,up,eta,eta3,map_mul,stretch_X,stretch_F _ _ _ (by decide),
    map_mul,map_pow,stretch_X,stretch_F _ _ _ (by decide),map_mul,map_pow,stretch_X,
    stretch_F _ _ _ (by decide),← pow_mul,← pow_mul]

lemma up_eta : up eta = X^7 * F 168 := by
  rw [eta,up,map_mul,stretch_X,stretch_F _ _ _ (by decide)]

theorem uc : IsUnit (red base) := by
  apply red_unit_coeff base 49
  rw [base,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,coeff_zero_eq_constantCoeff,cc_F]
  norm_num

theorem ud : IsUnit (red base3) := by
  apply red_unit_coeff base3 147
  rw [base3,coeff_stretch,if_pos (by decide)]
  change ¬(2:ℤ) ∣ coeff 49 base
  rw [base,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,coeff_zero_eq_constantCoeff,cc_F]
  norm_num

lemma twelve : (2:PS) ∣ eta^12 - dbl (dbl (eta^3)) := by
  have h := sixth.trans (sub_dvd_pow_sub_pow _ _ 2)
  obtain ⟨a,ha⟩ := sixth
  have e := congrArg dbl ha
  rw [map_sub,map_mul,map_ofNat, show eta^6=(eta^3)^2 by ring, map_pow] at e
  rw [show eta^12-dbl (dbl (eta^3)) = ((eta^6)^2 - (dbl (eta^3))^2) +
    ((dbl (eta^3))^2 - dbl (dbl (eta^3))) by ring]
  exact dvd_add h ⟨_,e⟩

theorem u12 : IsUnit (red (proj 3 (eta^12))) := by
  apply red_unit_coeff _ 108
  rw [coeff_proj,if_pos (by decide)]
  have h := Loc.two_cf twelve 108
  rw [map_sub,dbl,coeff_stretch,if_pos (by decide),coeff_stretch,if_pos (by decide)] at h
  have a : coeff 27 (eta^3) = -3 := by
    simpa [eta,Jacobi.cubic] using Jacobi.scaled_at 1 1 (by decide)
  change (2:ℤ) ∣ coeff 108 (eta^12) - coeff 27 (eta^3) at h
  omega

lemma proj3 (a : PS) : proj 3 (stretch 3 (by decide) a) = stretch 3 (by decide) (proj 1 a) := by
  ext n
  rw [coeff_proj,coeff_stretch,coeff_stretch,coeff_proj]
  split_ifs <;> first | rfl | omega

lemma proj0 (a : PS) : proj 0 (stretch 3 (by decide) a) = stretch 3 (by decide) (proj 0 a) := by
  ext n
  rw [coeff_proj,coeff_stretch,coeff_stretch,coeff_proj]
  split_ifs <;> first | rfl | omega

theorem yz : red (proj 3 (eta3^3)) = 0 := by
  have h : proj 1 (eta^3) = 0 := by
    ext n
    rw [coeff_proj,map_zero]
    split_ifs with hn
    · exact j_support _ (.inl hn)
    · rfl
  rw [←stretch3_eta,←map_pow,proj3,h,map_zero,map_zero]

lemma proj2_dvd (a : PS) (i : ℕ) (h : (2:PS) ∣ a) : (2:PS) ∣ proj i a := by
  apply Pairing7.divis
  intro n
  rw [coeff_proj]
  split_ifs
  · exact Loc.two_cf h n
  · exact dvd_zero _

lemma proj_sub (a b : PS) (i : ℕ) : proj i (a-b) = proj i a - proj i b := by
  rw [sub_eq_add_neg,proj_add,proj_neg,sub_eq_add_neg]

theorem y12 : 2*red (proj 3 (eta3^12)) = 0 := by
  have h : proj 1 (dbl (dbl (eta^3))) = 0 := by
    ext n
    rw [coeff_proj,map_zero]
    split_ifs with hn
    · rw [dbl,coeff_stretch]
      split_ifs with hd
      · apply avoids_double j_support
        unfold sqr
        omega
      · rfl
    · rfl
  have a := proj2_dvd _ 1 twelve
  rw [proj_sub,h,sub_zero] at a
  obtain ⟨b,hb⟩ := a
  rw [←stretch3_eta,←map_pow,proj3,hb,map_mul,map_ofNat]
  exact two_dvd _ (dvd_mul_right _ _)

theorem pair_top : 2*red (proj 3 (eta^3*eta3^3)) = 2*red (proj 3 (eta^12)) := by
  have a : (2:PS) ∣ eta^3 * eta3^3 - (eta^12 + eta3^12) := pairing
  have h := two_dvd _ (proj2_dvd _ 3 a)
  rw [proj_sub,proj_add,map_sub,map_add,mul_sub,mul_add,y12,add_zero] at h
  exact sub_eq_zero.mp h

lemma stretch49_eta : stretch 49 (by decide) eta = base := by
  rw [eta,base,map_mul,stretch_X,stretch_F _ _ _ (by decide),Nat.mul_comm 49 24]

lemma stretch49_eta3 : stretch 49 (by decide) eta3 = base3 := by
  rw [eta3,base3,base,map_mul,map_pow,stretch_X,stretch_F _ _ _ (by decide),
    map_mul,map_pow,stretch_X,stretch_F _ _ _ (by decide),←pow_mul,←pow_mul]

theorem pair_base : 2*(red base)^3*(red base3)^3 = 2*((red base)^12+(red base3)^12) := by
  have a : (2:PS) ∣ eta^3 * eta3^3 - (eta^12 + eta3^12) := pairing
  obtain ⟨b,hb⟩ := a
  have h := congrArg (stretch 49 (by decide)) hb
  simp only [map_sub,map_add,map_mul,map_ofNat,map_pow,stretch49_eta,stretch49_eta3] at h
  have hd := two_dvd _ (show (2:PS) ∣ base^3 * base3^3 - (base^12 + base3^12) from ⟨_,h⟩)
  simp only [map_sub,map_add,map_mul,map_pow,mul_sub] at hd
  rw [mul_assoc]
  exact sub_eq_zero.mp hd

lemma proj_eta14 : (2:PS) ∣ proj 0 (eta^14) - (base^14 + C7^2) := by
  rw [proj_up,pi0,eta,C7,up_eta]
  exact pairing7

theorem pair_a : 2*red (proj 0 (eta^14)) = 2*((red base)^14+(red C7)^2) := by
  have h := two_dvd _ proj_eta14
  rw [map_sub,map_add,map_pow,map_pow,mul_sub] at h
  exact sub_eq_zero.mp h

theorem pair_b : 2*red (proj 0 (eta3^14)) = 2*((red base3)^14+(red D7)^2) := by
  obtain ⟨a,ha⟩ := proj_eta14
  have h := congrArg (stretch 3 (by decide)) ha
  rw [map_sub,←proj0,map_pow,stretch3_eta,map_add,map_pow,map_pow,stretch3_C7,map_mul,map_ofNat] at h
  have hd := two_dvd _ (show (2:PS) ∣ proj 0 (eta3^14) - (base3^14 + D7^2) from ⟨_,h⟩)
  rw [map_sub,map_add,map_pow,map_pow,mul_sub] at hd
  exact sub_eq_zero.mp hd

end
end MST87.Seven
