import MST87.Key
import MST87.First

namespace MST87
open PowerSeries
noncomputable section

theorem v_sq : VV^2 * (theta 1 ^ 3 * F 2 ^ 3) = theta 3 * F 6 := by
  rw [← mul_pow, show theta 1 * F 2 = F 1^2 from gauss 1 (by decide),
    show theta 3 * F 6 = F 3^2 from gauss 3 (by decide), pow_right_comm, ← mul_pow,VV_clear]

theorem vn_sq : (negq VV)^2 * (phi 1 ^ 3 * F 2 ^ 3) = phi 3 * F 6 := by
  have e := congrArg negq VV_clear
  rw [map_mul, map_pow] at e
  rw [← mul_pow, phi_gauss,phi_gauss_three, pow_right_comm, ← mul_pow,e]

theorem v_cross : (VV * negq VV) * (theta 2 ^ 3 * F 2 ^ 3) = theta 6 * F 6 := by
  have e := congrArg negq VV_clear
  rw [map_mul,map_pow] at e
  have a : F 1 * negq (F 1) = theta 2 * F 2 := by
    apply mul_right_cancel₀ (FC 4)
    rw [F_twist,mul_right_comm,show theta 2 * F 4 = F 2 ^ 2 from gauss 2 (by decide)]
    ring
  have c : F 3 * negq (F 3) = theta 6 * F 6 := by
    apply mul_right_cancel₀ (FC 12)
    rw [F_twist_three,mul_right_comm,show theta 6 * F 12 = F 6 ^ 2 from gauss 6 (by decide)]
    ring
  rw [← c,← mul_pow,← a,mul_pow,mul_mul_mul_comm VV _ _ _,VV_clear,e]

theorem v_plus :
    (VV + negq VV)^2 * (theta 2 ^ 6 * F 2 ^ 3) * (psi 2 * psi 6) =
    F 6 * (4 * psi 4^2 * phi 2^2 * theta 6^2) := by
  rw [← secondKey,← mul_assoc (F 6) _ (psi 2 * psi 6)]
  congr 1
  have hz : theta 2^6 = (theta 1 * phi 1)^3 := by rw [theta_mul_phi_one, ← pow_mul]
  calc
    _ = (VV^2 * (theta 1 ^ 3 * F 2 ^ 3))*phi 1^3 +
        ((negq VV)^2 * (phi 1 ^ 3 * F 2 ^ 3))*theta 1^3 +
        2*((VV * negq VV) * (theta 2 ^ 3 * F 2 ^ 3))*theta 2^3 := by
      rw [add_sq,add_mul,add_mul]
      linear_combination (VV^2+(negq VV)^2) * F 2^3 * hz
    _ = _ := by rw [v_sq,vn_sq,v_cross]; ring

theorem v_factor : theta 2^6 * F 2^3 * (psi 2 * psi 6) * (F 4^4 * F 6) =
    F 2^14 * F 12^2 := by
  have t2 : theta 2 * F 4 = F 2^2 := gauss 2 (by decide)
  have p2 : psi 2 * F 2 = F 4^2 := psi_prod 2 (by decide)
  have p6 : psi 6 * F 6 = F 12^2 := psi_prod 6 (by decide)
  calc
    _ = (theta 2*F 4)^6 * F 2^2 * (psi 6*F 6) := by
      linear_combination F 2^2 * theta 2^6 * F 4^4 * psi 6 * F 6 * p2
    _ = _ := by rw [t2,p6]; ring

theorem v_other : F 6 * (4 * psi 4^2 * phi 2^2 * theta 6^2) * (F 2^4 * F 12^2) =
    4 * F 6^5 * F 4^8 := by
  have a : psi 4 * phi 2 * F 2^2 = F 4^4 := by
    apply mul_right_cancel₀ (FC 4)
    calc
      _ = phi 2 * F 2^2 * (psi 4 * F 4) := by ring
      _ = _ := by rw [show psi 4 * F 4 = F 8^2 from psi_prod 4 (by decide),
          show phi 2 * F 2^2 * F 8^2 = F 4^5 from phi_prod 2 (by decide)]; ring
  calc
    _ = 4 * F 6 * (psi 4 * phi 2 * F 2^2)^2 * (theta 6*F 12)^2 := by ring
    _ = _ := by rw [a, show theta 6 * F 12 = F 6^2 from gauss 6 (by decide)]; ring

theorem secondDissect :
    (VV + negq VV) * (F 2 ^ 9 * F 12 ^ 2) = 2 * (F 4 ^ 6 * F 6 ^ 3) := by
  have h : ((VV + negq VV) * (F 2^9 * F 12^2))^2 = (2*(F 4^6 * F 6^3))^2 := by
    calc
      _ = (VV + negq VV)^2 * (F 2^14 * F 12^2) * (F 2^4 * F 12^2) := by ring
      _ = (VV + negq VV)^2 * (theta 2 ^ 6 * F 2 ^ 3) * (psi 2 * psi 6) *
            (F 2^4 * F 12^2) * (F 4^4 * F 6) := by rw [← v_factor]; ring
      _ = _ := by rw [v_plus,v_other]; ring
  have h1 : constantCoeff VV = 1 := by simpa using congrArg constantCoeff VV_clear
  have h2 : constantCoeff (negq VV) = 1 := by
    rw [← coeff_zero_eq_constantCoeff,negq,coeff_rescale,pow_zero,one_mul,
      coeff_zero_eq_constantCoeff,h1]
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_right fun e => ?_
  have h3 := congrArg constantCoeff e
  norm_num [h1,h2,map_ofNat] at h3

end
end MST87
