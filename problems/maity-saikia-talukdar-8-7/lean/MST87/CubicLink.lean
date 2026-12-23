import MST87.CubicFactor
namespace MST87
open PowerSeries
noncomputable section

theorem link_B (h : (F 3^3 * negq (F 1) - negq (F 3)^3 * F 1) * F 4 =
    2 * X * F 12^3 * (F 1 * negq (F 1))) :
    AA 1 ^ 2 = phi 3 * AA 2 + 2 * X * negq (BB 1) * psi 6 := by
  have a : AA 1 * (F 1 * F 6) = F 2 * F 3^2 := AA_clear 1
  have b : AA 2 * (F 2 * F 12) = F 4 * F 6^2 := AA_clear 2
  have p : psi 6 * F 6 = F 12^2 := psi_prod 6 (by decide)
  have L : AA 1^2 * (F 1 * F 2 * F 6^2) = F 3 * (F 3^3 * negq (F 1) * F 4) := by
    apply mul_right_cancel₀ (FC 1)
    calc
      _ = (AA 1 * (F 1 * F 6))^2 * F 2 := by ring
      _ = F 3^4 * (F 1 * negq (F 1) * F 4) := by rw [a,F_twist]; ring
      _ = _ := by ring
  have M : phi 3 * AA 2 * (F 1 * F 2 * F 6^2) =
      F 3 * (negq (F 3)^3 * F 1 * F 4) := by
    apply mul_right_cancel₀ (FC 12)
    calc
      _ = phi 3 * F 1 * F 6^2 * (AA 2 * (F 2 * F 12)) := by ring
      _ = F 1 * F 4 * (phi 3 * F 6) * F 6^3 := by rw [b]; ring
      _ = _ := by rw [phi_gauss_three, ← F_twist_three]; ring
  have R : negq (BB 1)*psi 6*(F 1*F 2*F 6^2) = F 3 * (F 12^3 * (F 1 * negq (F 1))) := by
    apply mul_right_cancel₀ (FC 4)
    calc
      _ = (negq (BB 1)*(F 1*F 4*F 6))*(psi 6 * F 6) * F 2 := by ring
      _ = F 3 * F 12^3 * (F 1 * negq (F 1) * F 4) := by rw [neg_BB_clear,p,F_twist]; ring
      _ = _ := by ring
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (FC 1) (FC 2)) (pow_ne_zero 2 (FC 6)))
  linear_combination L - M - 2 * X * R + F 3 * h

end
end MST87
