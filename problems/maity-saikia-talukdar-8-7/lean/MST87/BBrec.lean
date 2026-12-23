import MST87.CubicFactor

namespace MST87
noncomputable section
open PowerSeries

namespace CubicB
lemma odd_key : negq (BB 1) * (F 4 * F 6) = TT * (F 2 ^ 3 * F 12) := by
  apply mul_right_cancel₀ (F_nonzero 1)
  linear_combination neg_BB_clear - (F 2^2*F 12) * TT_clear

lemma even_key : BB 1 * (F 4 * F 6) = negq TT * (F 2 ^ 3 * F 12) := by
  simpa only [map_mul, map_pow, negq, rescale_rescale, neg_mul_neg, one_mul,
    rescale_one, RingHom.id_apply, show negq (F 4) = F 4 from negq_F_two 2 (by decide),
    show negq (F 6) = F 6 from negq_F_two 3 (by decide),
    show negq (F 2) = F 2 from negq_F_two 1 (by decide),
    show negq (F 12) = F 12 from negq_F_two 6 (by decide)] using congrArg negq odd_key

lemma neg_BB_four :
    stretch 4 (by decide) (negq (BB 1)) * (F 4 * F 16 * F 24) = F 8 ^ 2 * F 12 * F 48 := by
  simpa only [map_mul, map_pow, stretch_F 4 (by decide) 1 (by decide),
    stretch_F 4 (by decide) 4 (by decide), stretch_F 4 (by decide) 6 (by decide),
    stretch_F 4 (by decide) 2 (by decide), stretch_F 4 (by decide) 3 (by decide),
    stretch_F 4 (by decide) 12 (by decide)] using
      congrArg (stretch 4 (by decide)) neg_BB_clear

lemma odd_part :
    negq (BB 1) - BB 1 = 2 * X * stretch 4 (by decide) (negq (BB 1)) := by
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (FC 4) (FC 6)) (mul_ne_zero (FC 16) (FC 24)))
  linear_combination (F 16 * F 24) * odd_key - (F 16 * F 24) * even_key +
    F 12 * firstDissect firstKey firstCore psi_prod phi_prod - 2 * X * F 6 * neg_BB_four

lemma even_sq :
    (TT + negq TT)^2 * theta 2^2 * F 2^3 =
      2 * F 6 * (theta 4 * theta 12 + theta 2 * theta 6) := by
  linear_combination phi 1 * First.hs + theta 1 * First.hn + 2 * theta 2 * First.hc +
    F 6 * firstCore - (TT^2+(negq TT)^2)*F 2^3 * theta_mul_phi_one

lemma companion :
    (theta 4*theta 12 + theta 2*theta 6) * (psi 2*psi 6) =
      2 * psi 8 * phi 12 * (theta 4*theta 12) := by
  linear_combination -(2 * theta 4 * theta 12) * bc_ad - firstKey

lemma companion_prod :
    psi 8 * phi 12 * (theta 4*theta 12) * (F 8^2 * F 48^2) =
      F 16^2 * F 24^4 * F 4^2 := by
  apply mul_right_cancel₀ (F_nonzero 24)
  calc
    _ = (psi 8 * F 8) * (theta 4 * F 8) * (theta 12 * F 24) * (phi 12 * F 48^2) := by ring
    _ = F 16^2 * F 4^2 * (phi 12 * F 12^2 * F 48^2) := by
      rw [show psi 8 * F 8 = F 16^2 from psi_prod 8 (by decide),
          show theta 4 * F 8 = _ from gauss 4 (by decide),
          show theta 12 * F 24 = _ from gauss 12 (by decide)]
      ring
    _ = _ := by
      rw [show phi 12 * F 12^2 * F 48^2 = F 24^5 from phi_prod 12 (by decide)]
      ring

lemma tt_even_square :
    ((TT + negq TT) * (F 2 ^ 3 * F 12) * (F 8 * F 48))^2 =
      (2 * F 16 * F 24^2 * (F 4 * F 6))^2 := by
  linear_combination
    -(TT+negq TT)^2 * F 2^3 * (F 8^2 * F 48^2) * First.lprod psi_prod +
    (F 8^2 * F 48^2) * F 6 * (psi 2 * psi 6) * even_sq +
    2 * (F 8^2 * F 48^2) * F 6^2 * companion +
    4 * F 6^2 * companion_prod

lemma tt_even : (TT + negq TT) * (F 2 ^ 3 * F 12) * (F 8 * F 48) =
      2 * F 16 * F 24^2 * (F 4 * F 6) := by
  refine Or.resolve_right (sq_eq_sq_iff_eq_or_eq_neg.mp tt_even_square) ?_
  exact fun h => by
    have h0 : constantCoeff (negq TT) = 1 := by
      simpa only [negq, ← coeff_zero_eq_constantCoeff, coeff_rescale, pow_zero, one_mul] using
        First.cc_tt
    simpa [First.cc_tt, h0, map_ofNat] using congrArg constantCoeff h

lemma even_part : negq (BB 1) + BB 1 = 2 * AA 8 := by
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (FC 4) (FC 6)) (mul_ne_zero (FC 8) (FC 48)))
  have h : AA 8 * (F 8 * F 48) = F 16 * F 24 ^ 2 := AA_clear 8
  linear_combination (F 8 * F 48) * odd_key + (F 8 * F 48) * even_key + tt_even -
    2 * (F 4 * F 6) * h

end CubicB

theorem BB_rec : BB 1 = AA 8 - X * stretch 4 (by decide) (negq (BB 1)) := by
  apply mul_left_cancel₀ two_nz
  linear_combination CubicB.even_part - CubicB.odd_part
end
end MST87
