import A3.Core
import Mathlib.RingTheory.PowerSeries.Basic

namespace A3
open PowerSeries

theorem weight_zero : Module.finrank ℚ (symbols 0) = 1 :=
  letI := Fintype.ofFinite (NormalWords Normal 0)
  (coordinates 0).finrank_eq.trans ((Module.finrank_pi ℚ).trans
    (Nat.card_eq_fintype_card.symm.trans (normalCount_zero Normal trivial)))

/-- Ordinary generating series, including the empty symbol. -/
noncomputable def symbolSeries : PowerSeries ℚ :=
  PowerSeries.mk fun k => (Module.finrank ℚ (symbols k) : ℚ)

private theorem coeff_start : coeff 0 symbolSeries = 1 := by
  simp only [symbolSeries, coeff_mk, weight_zero, Nat.cast_one]

private theorem coeff_pos (n : ℕ) :
    coeff (n + 1) symbolSeries = 3/2 * 4^n + 2 * 3^n - 2^n / 2 :=
  (coeff_mk ..).trans (he_li_yang n)

private theorem recurrence_series :
    symbolSeries - C 9 * (X * symbolSeries) +
      C 26 * (X * (X * symbolSeries)) - C 24 * (X * (X * (X * symbolSeries))) =
    1 - C 6 * X ^ 1 + C 10 * X ^ 2 - C 5 * X ^ 3 := by
  apply PowerSeries.ext
  rintro (_ | _ | _ | _ | n)
  all_goals simp only [map_add, map_sub, coeff_X_pow, coeff_C_mul, coeff_succ_X_mul,
    coeff_zero_X_mul, coeff_start, coeff_pos, coeff_one]
  all_goals norm_num [pow_add]
  rw [if_neg (by omega), if_neg (by omega)]
  ring

/-- The generating function identity in the formal power series ring.
Clearing the denominator keeps every coefficient, including the constant term. -/
theorem generating_function :
    (1 - 2 * X) * (1 - 3 * X) * (1 - 4 * X) * symbolSeries =
    (1 - X) * (1 - 5 * X + 5 * X ^ 2) := by
  have h := recurrence_series
  simp only [map_ofNat] at h
  linear_combination h

end A3
