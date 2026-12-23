import MST87.Second

namespace MST87
noncomputable section
open PowerSeries

namespace Bisection

lemma e_sq3 : phi 12^2 + 4*X^6*psi 24^2 = phi 6^2 := by
  have h := congrArg (stretch 3 (by decide)) e_sq
  simpa only [map_add,map_pow,map_mul,map_ofNat, stretch_X, ← pow_mul,
    stretch_phi 3 (by decide) 4 (by decide),stretch_phi 3 (by decide) 2 (by decide),
    stretch_psi 3 (by decide) 8 (by decide)] using h

lemma key :
    (phi 1 * theta 3^3 + theta 1 * phi 3^3 - 2*theta 2*theta 6^3) *
      (psi 2 * psi 6) = 4*X^2 * psi 12^2 * phi 6^2 * theta 2^2 := by
  have p : psi 12 ^ 2 = phi 12 * psi 24 := psi_sq 12 (by decide)
  have m := main_product
  rw [← uv_main] at m
  rw [← bc_ad, p, ← e_sq3, ← e_diff,spl1.1,spl1.2,spl3.1,spl3.2, pow_succ (theta 6) 2,
    ← e_diff3]
  linear_combination 2 * (phi 12 ^ 2 - 4 * X ^ 6 * psi 24 ^ 2) * m

lemma t1 : F 1 * negq (F 1) = theta 2 * F 2 := by
  apply mul_right_cancel₀ (FC 4)
  rw [F_twist,mul_right_comm,show theta 2 * F 4 = F 2 ^ 2 from gauss 2 (by decide)]
  ring

lemma t3 : F 3 * negq (F 3) = theta 6 * F 6 := by
  apply mul_right_cancel₀ (FC 12)
  rw [F_twist_three,mul_right_comm,show theta 6 * F 12 = F 6 ^ 2 from gauss 6 (by decide)]
  ring

lemma p6 : psi 12 * phi 6 * F 6^2 = F 12^4 := by
  apply mul_right_cancel₀ (FC 12)
  calc
    _ = phi 6 * F 6^2 * (psi 12 * F 12) := by ring
    _ = _ := by rw [show psi 12 * F 12 = F 24^2 from psi_prod 12 (by decide),
        show phi 6 * F 6^2 * F 24^2 = F 12^5 from phi_prod 6 (by decide)]; ring

lemma odd_sq :
    (F 3^3 * negq (F 1) - negq (F 3)^3 * F 1)^2 =
      (phi 1 * theta 3^3 + theta 1 * phi 3^3 - 2*theta 2*theta 6^3) * F 2 * F 6^3 := by
  calc
    _ = negq (F 1)^2*(F 3^2)^3 + F 1^2*(negq (F 3)^2)^3 -
      2*(F 1 * negq (F 1))*(F 3 * negq (F 3))^3 := by ring
    _ = _ := by
      rw [← phi_gauss,← phi_gauss_three, ← gauss 1 (by decide), ← gauss 3 (by decide), t1,t3]
      rw [show (2:ℕ)*3=6 by decide,Nat.mul_one]
      ring

lemma sq :
    ((F 3^3 * negq (F 1) - negq (F 3)^3 * F 1) * F 4)^2 =
      (2 * X * F 12^3 * (F 1 * negq (F 1)))^2 := by
  apply mul_right_cancel₀ (pow_ne_zero 2 (FC 12))
  rw [mul_pow,odd_sq]
  calc
    _ = (phi 1 * theta 3^3 + theta 1 * phi 3^3 - 2*theta 2*theta 6^3) * (psi 2 * psi 6) *
        (F 2^2 * F 6^4) := by
      rw [← show psi 2 * F 2 = F 4^2 from psi_prod 2 (by decide),
        ← show psi 6 * F 6 = F 12^2 from psi_prod 6 (by decide)]
      ring
    _ = 4*X^2 * (psi 12 * phi 6 * F 6^2)^2 * (theta 2 * F 2)^2 := by rw [key]; ring
    _ = _ := by rw [p6, t1]; ring

lemma sign :
    (F 3^3 * negq (F 1) - negq (F 3)^3 * F 1) * F 4 ≠
      -(2 * X * F 12^3 * (F 1 * negq (F 1))) := by
  intro h
  have cc (d : ℕ) : constantCoeff (negq (F d)) = 1 := by
    simpa only [negq, ← coeff_zero_eq_constantCoeff, coeff_rescale,pow_zero,one_mul] using cc_F d
  have cn (d : ℕ) : coeff 1 (negq (F d)) = -coeff 1 (F d) := by simp [negq,coeff_rescale]
  have bad := congrArg (coeff 1) h
  simp [coeff_one_mul,map_ofNat,cc,cn,First.cf1_F, pow_succ] at bad

end Bisection

theorem h_odd :
    (F 3^3 * negq (F 1) - negq (F 3)^3 * F 1) * F 4 =
      2 * X * F 12^3 * (F 1 * negq (F 1)) := by
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp Bisection.sq).resolve_right Bisection.sign

end
end MST87
