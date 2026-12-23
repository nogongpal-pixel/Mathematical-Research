import MST87.Twist
import MST87.Whole

namespace MST87
noncomputable section
open PowerSeries

private abbrev twice := stretch 2 (by decide)

private def HH : PS := VV * (F 4 ^ 2 * F 24) * invOfUnit (F 8 * F 12) 1

private theorem HH_clear : HH * (F 8 * F 12) = VV * (F 4 ^ 2 * F 24) := by
  rw [HH, mul_assoc, invOfUnit_mul _ _ (by simp), mul_one]

private theorem HH_odd : HH * (F 1 ^ 3 * F 8 * F 12) = F 3 * F 4 ^ 2 * F 24 := by
  calc
    _ = HH * (F 8 * F 12) * F 1 ^ 3 := by ring
    _ = VV * F 1 ^ 3 * (F 4 ^ 2 * F 24) := by rw [HH_clear, mul_right_comm]
    _ = _ := by rw [VV_clear, mul_assoc]

private theorem HH_doubled :
    twice HH * (F 2 ^ 3 * F 16 * F 24) = F 6 * F 8 ^ 2 * F 48 := by
  simpa only [twice, map_mul, map_pow, stretch_F 2 (by decide) 1 (by decide),
    stretch_F 2 (by decide) 8 (by decide), stretch_F 2 (by decide) 12 (by decide),
    stretch_F 2 (by decide) 3 (by decide), stretch_F 2 (by decide) 4 (by decide),
    stretch_F 2 (by decide) 24 (by decide)] using congrArg twice HH_odd

private theorem JJ_doubled :
    twice JJ * (F 2 ^ 9 * F 8 * F 12 ^ 3) = F 4 ^ 8 * F 6 ^ 3 * F 24 := by
  simpa only [twice, map_mul, map_pow, stretch_F 2 (by decide) 1 (by decide),
    stretch_F 2 (by decide) 4 (by decide), stretch_F 2 (by decide) 6 (by decide),
    stretch_F 2 (by decide) 2 (by decide), stretch_F 2 (by decide) 3 (by decide),
    stretch_F 2 (by decide) 12 (by decide)] using congrArg twice JJ_clear

private theorem HH_negq : negq HH * (F 8 * F 12) = negq VV * (F 4 ^ 2 * F 24) := by
  simpa only [map_mul, map_pow, show negq (F 8) = F 8 from negq_F_two 4 (by decide),
    show negq (F 12) = F 12 from negq_F_two 6 (by decide),
    show negq (F 4) = F 4 from negq_F_two 2 (by decide),
    show negq (F 24) = F 24 from negq_F_two 12 (by decide)] using congrArg negq HH_clear

private theorem odd_eq
    (h1 : (TT - negq TT) * (F 2 ^ 3 * F 16 * F 24) = 2 * X * (F 6 * F 8 ^ 2 * F 48)) :
    TT - negq TT = 2 * X * twice HH := by
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 (F_nonzero 2))
    (F_nonzero 16)) (F_nonzero 24))
  rw [h1, mul_assoc (2*X : PS), HH_doubled]

private theorem even_eq
    (h2 : (VV + negq VV) * (F 2 ^ 9 * F 12 ^ 2) = 2 * (F 4 ^ 6 * F 6 ^ 3)) :
    HH + negq HH = 2 * twice JJ := by
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 9 (F_nonzero 2))
    (F_nonzero 8)) (pow_ne_zero 3 (F_nonzero 12)))
  calc
    _ = (HH + negq HH) * (F 8 * F 12) * (F 2 ^ 9 * F 12 ^ 2) := by ring
    _ = (VV + negq VV) * (F 2 ^ 9 * F 12 ^ 2) * (F 4 ^ 2 * F 24) := by
      rw [add_mul, HH_clear, HH_negq, ← add_mul, mul_right_comm]
    _ = _ := by rw [h2, mul_assoc (2:PS) (twice JJ), JJ_doubled] ; ring

private theorem odd_coeff (a b : PS) (e : a - negq a = 2 * X * twice b) (n : ℕ) :
    coeff (2*n+1) a = coeff n b := by
  have h := congrArg (coeff (2*n+1)) e
  simp [map_sub, negq, coeff_rescale, (show Odd (2*n+1) from ⟨n, rfl⟩).neg_one_pow,
    mul_assoc, cn2, coeff_succ_X_mul, twice, coeff_stretch, Nat.mul_div_cancel_left _ (by decide : 0<2)] at h
  omega

private theorem even_coeff (a b : PS) (e : a + negq a = 2 * twice b) (n : ℕ) :
    coeff (2*n) a = coeff n b := by
  have h := congrArg (coeff (2*n)) e
  simp [map_add, negq, coeff_rescale, pow_mul (-1:ℤ) 2, cn2, twice, coeff_stretch,
    Nat.mul_div_cancel_left _ (by decide : 0<2)] at h
  omega

theorem extract
    (h1 : (TT - negq TT) * (F 2 ^ 3 * F 16 * F 24) = 2 * X * (F 6 * F 8 ^ 2 * F 48))
    (h2 : (VV + negq VV) * (F 2 ^ 9 * F 12 ^ 2) = 2 * (F 4 ^ 6 * F 6 ^ 3)) :
    Dissection := by
  intro n
  simpa only [TT, JJ, coeff_mk, show 2*(2*n)+1 = 4*n+1 by omega] using
    (odd_coeff _ _ (odd_eq h1) (2*n)).trans (even_coeff _ _ (even_eq h2) n)
end
end MST87
