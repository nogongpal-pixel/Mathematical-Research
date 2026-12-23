import MST87.CubicBase
import MST87.First
namespace MST87
open PowerSeries
noncomputable section

theorem neg_BB_clear : negq (BB 1) * (F 1 * F 4 * F 6) = F 2^2 * F 3 * F 12 := by
  have h : negq (BB 1) * (F 2 * negq (F 3)) = negq (F 1) * F 6^2 := by
    have e : BB 1 * (F 2 * F 3) = F 1 * F 6^2 := BB_clear 1
    simpa only [map_mul,map_pow,show negq (F 2)=F 2 from negq_F_two 1 (by decide),
      show negq (F 6)=F 6 from negq_F_two 3 (by decide)] using congrArg negq e
  apply mul_right_cancel₀ (mul_ne_zero (FC 2) (pow_ne_zero 2 (FC 6)))
  calc
    _ = negq (BB 1) * (F 1 * F 4 * F 2) * F 6^3 := by ring
    _ = (negq (BB 1) * (F 2 * negq (F 3))) * (F 1 * F 4 * F 3 * F 12) := by
      rw [← F_twist_three]
      ring
    _ = (F 1 * negq (F 1) * F 4)*(F 6^2 * F 3 * F 12) := by rw [h]; ring
    _ = _ := by rw [F_twist]; ring

lemma link_A : AA 1 * psi 3 = negq (BB 1) * AA 2 := by
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (FC 1) (FC 6))
    (mul_ne_zero (FC 4) (FC 12)))
  have a : AA 1 * (F 1 * F 6) = F 2 * F 3^2 := AA_clear 1
  have b : AA 2 * (F 2 * F 12) = F 4 * F 6^2 := AA_clear 2
  have p : psi 3 * F 3 = F 6^2 := psi_prod 3 (by decide)
  calc
    _ = (AA 1 * (F 1 * F 6)) * psi 3 * (F 4 * F 12) := by ring
    _ = (psi 3 * F 3) * (F 2 * F 3 * F 4 * F 12) := by rw [a]; ring
    _ = F 2 * F 3 * F 12 * (AA 2 * (F 2 * F 12)) := by rw [p,b]; ring
    _ = _ := by linear_combination - (AA 2 * F 12) * neg_BB_clear

end
end MST87
