import MST87.Whole
import MST87.Twist

namespace MST87
noncomputable section
open PowerSeries

theorem negq_stretch_three (g : PS) :
    stretch 3 (by decide) (negq g) = negq (stretch 3 (by decide) g) := by
  ext n
  by_cases h : 3 ∣ n
  · rcases h with ⟨k, rfl⟩
    simp [negq, coeff_rescale, coeff_stretch, pow_mul]
  · simp [negq, coeff_rescale, coeff_stretch,h]

theorem F_twist_three : F 3 * negq (F 3) * F 12 = F 6 ^ 3 := by
  simpa only [map_mul, map_pow, negq_stretch_three, stretch_F 3 (by decide) 1 (by decide),
    stretch_F 3 (by decide) 2 (by decide), stretch_F 3 (by decide) 4 (by decide)] using
      congrArg (stretch 3 (by decide)) F_twist

theorem phi_gauss_three : phi 3 * F 6 = negq (F 3)^2 := by
  simpa only [map_mul, map_pow, negq_stretch_three, stretch_F 3 (by decide) 1 (by decide),
    stretch_F 3 (by decide) 2 (by decide), stretch_phi 3 (by decide) 1 (by decide)] using
      congrArg (stretch 3 (by decide)) phi_gauss

namespace First

lemma tt_neg : negq TT * (negq (F 1) * F 2) = negq (F 3) := by
  simpa only [map_mul, show negq (F 2) = F 2 from negq_F_two 1 (by decide)] using
    congrArg negq TT_clear

lemma hs : TT^2 * theta 1 * F 2^3 = theta 3 * F 6 := by
  calc
    _ = TT^2 * (theta 1 * F 2) * (F 2)^2 := by ring
    _ = (TT * (F 1 * F 2))^2 := by
      rw [show theta 1 * F 2 = F 1^2 from gauss 1 (by decide)]
      ring
    _ = _ := by rw [TT_clear, show theta 3 * F 6 = _ from gauss 3 (by decide)]

lemma hn : (negq TT)^2 * phi 1 * F 2^3 = phi 3 * F 6 := by
  calc
    _ = (negq TT)^2 * (phi 1 * F 2) * (F 2)^2 := by ring
    _ = (negq TT * (negq (F 1) * F 2))^2 := by rw [phi_gauss]; ring
    _ = _ := by rw [tt_neg, phi_gauss_three]

lemma hc : TT * negq TT * theta 2 * F 2^3 = theta 6 * F 6 := by
  apply mul_right_cancel₀ (mul_ne_zero (F_nonzero 4) (F_nonzero 12))
  calc
    _ = TT * negq TT * (theta 2 * F 4) * F 2^3 * F 12 := by ring
    _ = TT * negq TT * F 2^2 * (F 1 * negq (F 1) * F 4) * F 12 := by
      rw [F_twist,show theta 2 * F 4 = _ from gauss 2 (by decide)]
    _ = (TT * (F 1 * F 2)) * (negq TT * (negq (F 1) * F 2)) * F 12 * F 4 := by ring
    _ = _ := by
      rw [TT_clear, tt_neg, F_twist_three]
      have gh : theta 6 * F 12 = F 6^2 := gauss 6 (by decide)
      linear_combination - F 6 * F 4 * gh

lemma odd_sq (core : phi 1 * theta 3 + theta 1 * phi 3 = 2 * (theta 4 * theta 12)) :
    (TT - negq TT)^2 * theta 2^2 * F 2^3 =
      2 * F 6 * (theta 4 * theta 12 - theta 2 * theta 6) := by
  linear_combination phi 1 * hs + theta 1 * hn - 2 * theta 2 * hc +
    F 6 * core - (TT^2+(negq TT)^2)*F 2^3 * theta_mul_phi_one

lemma lprod (psi_prod : ∀ d : ℕ, 0 < d → psi d * F d = F (2*d)^2) :
    theta 2^2 * (psi 2 * psi 6) * F 6 = F 2^3 * F 12^2 := by
  apply mul_right_cancel₀ (F_nonzero 2)
  calc
    _ = theta 2^2 * (psi 2 * F 2) * (psi 6 * F 6) := by ring
    _ = (theta 2 * F 4)^2 * F 12^2 := by
      rw [psi_prod 2 (by decide), psi_prod 6 (by decide), mul_pow]
    _ = _ := by rw [show theta 2 * F 4 = _ from gauss 2 (by decide)]; ring

lemma rprod (psi_prod : ∀ d : ℕ, 0 < d → psi d * F d = F (2*d)^2)
    (phi_prod : ∀ d : ℕ, 0 < d → phi d * F d^2 * F (4*d)^2 = F (2*d)^5) :
    phi 4 * psi 24 * (theta 4 * theta 12) * (F 16^2 * F 24^2) =
      F 8^4 * F 48^2 * F 12^2 := by
  apply mul_right_cancel₀ (F_nonzero 8)
  calc
    _ = phi 4 * F 16^2 * (psi 24 * F 24) * (theta 4 * F 8) * (theta 12 * F 24) := by ring
    _ = (phi 4 * F 4^2 * F 16^2) * F 48^2 * F 12^2 := by
      rw [show theta 4 * F 8 = _ from gauss 4 (by decide),
        show theta 12 * F 24 = _ from gauss 12 (by decide), psi_prod 24 (by decide)]
      rw [show (2:ℕ)*24 = 48 by decide]
      ring
    _ = _ := by rw [show phi 4 * F 4^2 * F 16^2 = F 8^5 from phi_prod 4 (by decide)]; ring

lemma cf1_F (d : ℕ) : coeff 1 (F d) = (if 1 = d then -1 else 0) := by
  simp [F, f, coeff_X_pow, apply_ite Neg.neg]

lemma cc_tt : constantCoeff TT = 1 := by
  simpa using congrArg constantCoeff TT_clear

lemma cf1_tt : coeff 1 TT = 1 := by
  have h := congrArg (coeff 1) TT_clear
  simp [coeff_one_mul,cc_tt, cf1_F] at h
  omega

lemma root_sign :
    (TT - negq TT) * (F 2 ^ 3 * F 16 * F 24) ≠ -(2 * X * (F 6 * F 8 ^ 2 * F 48)) := by
  intro h
  have h0 : constantCoeff (negq TT) = 1 := by
    simpa only [negq, ← coeff_zero_eq_constantCoeff, coeff_rescale, pow_zero, one_mul] using cc_tt
  have h1 : coeff 1 (negq TT) = -1 := by simp [negq, coeff_rescale, cf1_tt]
  have bad := congrArg (coeff 1) h
  simp [coeff_one_mul,map_ofNat,cc_tt,cf1_tt,h0,h1] at bad

end First

theorem firstDissect
    (firstKey : (theta 4 * theta 12 - theta 2 * theta 6) * (psi 2 * psi 6) =
      2 * X^2 * phi 4 * psi 24 * (theta 4 * theta 12))
    (firstCore : phi 1 * theta 3 + theta 1 * phi 3 = 2 * (theta 4 * theta 12))
    (psi_prod : ∀ d : ℕ, 0 < d → psi d * F d = F (2*d)^2)
    (phi_prod : ∀ d : ℕ, 0 < d → phi d * F d^2 * F (4*d)^2 = F (2*d)^5) :
    (TT - negq TT) * (F 2 ^ 3 * F 16 * F 24) = 2 * X * (F 6 * F 8 ^ 2 * F 48) := by
  refine Or.resolve_right (sq_eq_sq_iff_eq_or_eq_neg.mp ?_) First.root_sign
  apply mul_right_cancel₀ (pow_ne_zero 2 (F_nonzero 12))
  have hL := First.lprod psi_prod
  have hR := First.rprod psi_prod phi_prod
  have hS := First.odd_sq firstCore
  linear_combination
    -(TT-negq TT)^2 * F 2^3 * (F 16^2 * F 24^2) * hL +
    (F 16^2 * F 24^2) * F 6 * (psi 2 * psi 6) * hS +
    2 * (F 16^2 * F 24^2) * F 6^2 * firstKey +
    4 * X^2 * F 6^2 * hR

end
end MST87
