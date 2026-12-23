import MST87.BisectionFull

namespace MST87
noncomputable section
open PowerSeries

namespace Pairing

lemma fUnit (d : ℕ) : IsUnit (F d) :=
  ⟨⟨F d, invOfUnit (F d) 1,mul_invOfUnit _ _ (cc_F d), invOfUnit_mul _ _ (cc_F d)⟩,rfl⟩

lemma f2 (d : ℕ) (hd : 0 < d) : (2:PS) ∣ F d^2 - F (2*d) := by
  rw [← gauss d hd,theta,add_mul,one_mul,add_sub_cancel_left,mul_assoc]
  exact dvd_mul_right _ _

lemma psi2 (d : ℕ) (hd : 0 < d) : (2:PS) ∣ psi d - F d^3 := by
  apply ((fUnit d).dvd_mul_right).mp
  rw [sub_mul,psi_prod d hd, show F d^3 * F d = (F d^2)^2 by ring]
  exact (dvd_sub_comm.mp ((f2 d hd).trans (sub_dvd_pow_sub_pow _ _ 2)))

lemma a2 : (2:PS) ∣ AA 1 - F 1 := by
  apply (((fUnit 1).mul (fUnit 6)).dvd_mul_right).mp
  rw [sub_mul,show AA 1 * (F 1 * F 6) = F 2 * F 3^2 from AA_clear 1,
    show F 2 * F 3^2 - F 1 * (F 1 * F 6) = F 2*(F 3^2-F 6) - F 6*(F 1^2-F 2) by ring]
  exact dvd_sub (dvd_mul_of_dvd_right (f2 3 (by decide)) _)
    (dvd_mul_of_dvd_right (f2 1 (by decide)) _)

lemma initial : (2:PS) ∣ F 1^3 * F 3^3 - (F 1^12 + X * F 3^12) := by
  obtain ⟨a,ha⟩ := a2.trans (sub_dvd_pow_sub_pow _ _ 3)
  obtain ⟨b,hb⟩ := psi2 3 (by decide)
  obtain ⟨c,hc⟩ := (psi2 1 (by decide)).trans (sub_dvd_pow_sub_pow _ _ 4)
  obtain ⟨d,hd⟩ := (psi2 3 (by decide)).trans (sub_dvd_pow_sub_pow _ _ 4)
  refine ⟨-a * psi 3 - F 1^3 * b + c - X*d - X * F 3^12,?_⟩
  linear_combination A_four - psi 3 * ha - F 1^3 * hb + hc - X*hd

end Pairing

theorem pairing :
    (2:PS) ∣ (X*F 24)^3 * (X^3*F 72)^3 - ((X*F 24)^12+(X^3*F 72)^12) := by
  obtain ⟨a,h⟩ := Pairing.initial
  have t := congrArg (stretch 24 (by decide)) h
  simp only [map_sub, map_mul,map_ofNat,map_pow,map_add,
    stretch_F 24 (by decide) 1 (by decide),stretch_F 24 (by decide) 3 (by decide),stretch_X,
    Nat.mul_one,show (24:ℕ)*3=72 by decide] at t
  exact ⟨X^12 * stretch 24 (by decide) a,by linear_combination X^12 * t⟩

end
end MST87
