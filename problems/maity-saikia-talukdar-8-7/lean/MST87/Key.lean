import MST87.Core
namespace MST87
open PowerSeries
noncomputable section

lemma e_sq : phi 4^2 + 4*X^2*psi 8^2 = phi 2^2 := by
  have h := dup_one
  rw [spl1.1,spl1.2] at h
  apply mul_left_cancel₀ two_nz
  linear_combination h

lemma e_diff : phi 4^2 - 4*X^2*psi 8^2 = theta 2^2 := by
  rw [← theta_mul_phi_one, spl1.1,spl1.2]
  ring

lemma e_diff3 : phi 12^2 - 4*X^6*psi 24^2 = theta 6^2 := by
  have h : theta 3 * phi 3 = theta 6^2 := theta_mul_phi 3 (by decide)
  rw [← h,spl3.1,spl3.2]
  ring

theorem secondKey :
    (phi 1 ^ 3 * theta 3 + theta 1 ^ 3 * phi 3 + 2 * theta 2 ^ 3 * theta 6) *
      (psi 2 * psi 6) = 4 * psi 4 ^ 2 * phi 2 ^ 2 * theta 6 ^ 2 := by
  have e := ringC _ _ _ _ _ _ _ _ uv_main e_diff e_diff3 main_product
  have h : psi 4 ^ 2 = phi 4 * psi 8 := psi_sq 4 (by decide)
  rw [← bc_ad,h,← e_sq,spl1.1,spl1.2,spl3.1,spl3.2]
  rw [← uv_main] at e
  linear_combination 2 * e

end
end MST87
