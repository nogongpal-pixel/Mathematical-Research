import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The regularized one-dimensional Fourier kernel at the midpoint

This calculation works directly in the original frequency variable.
The integral is a Lebesgue integral over the positive half line.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace K3.Green

def radius (h x : ℝ) : ℝ := Real.sqrt (1 + h^2 * x^2 / 4)

def density (h x : ℝ) : ℝ :=
  (1 / radius h x - 1 + if x < 1 then h^2 * x^2 / 8 else 0) / x^3

def value (h : ℝ) : ℝ := (2 / Real.pi) * ∫ x in Ioi (0 : ℝ), density h x

private def low (h x : ℝ) : ℝ :=
  h^2 / 8 * (Real.log (1 + radius h x) - (1 + radius h x)⁻¹)

private def high (h x : ℝ) : ℝ := low h x - h^2 / 8 * Real.log x

private theorem radius_sq (h x : ℝ) : (radius h x)^2 = 1 + h^2 * x^2 / 4 :=
  Real.sq_sqrt (by positivity)

private theorem combine {h : ℝ} (hh : 0 < h)
    (l : IntervalIntegrable (density h) volume 0 1)
    (u : IntegrableOn (density h) (Ioi 1))
    (lo : ∫ x in (0 : ℝ)..1, density h x = low h 1 - low h 0)
    (hi : ∫ x in Ioi (1 : ℝ), density h x =
      h^2 / 8 * Real.log (h / 2) - high h 1) :
    value h = h^2 / (4 * Real.pi) * (Real.log (h / 4) + 1/2) := by
  rw [value, ← intervalIntegral.integral_interval_add_Ioi' l u, lo, hi, high, Real.log_one]
  rw [Real.log_div hh.ne' (two_ne_zero (α := ℝ)), Real.log_div hh.ne' (by norm_num : (4 : ℝ) ≠ 0),
    show Real.log 4 = 2 * Real.log 2 from by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]]
  norm_num [low, radius]
  ring

private theorem radius_ge (h x : ℝ) : 1 ≤ radius h x :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))

private theorem radius_pos (h x : ℝ) : 0 < radius h x :=
  lt_of_lt_of_le zero_lt_one (radius_ge h x)

private theorem rad_plus_pos (h x : ℝ) : 0 < 1 + radius h x :=
  add_pos zero_lt_one (radius_pos h x)

private theorem deriv_radius (h x : ℝ) :
    HasDerivAt (radius h) (h^2 * x / (4 * radius h x)) x :=
  ((((hasDerivAt_pow 2 x).const_mul (h^2)).div_const 4).const_add 1).sqrt
    (by positivity) |>.congr_deriv (by
      unfold radius
      ring)

private def rate (h x y : ℝ) : ℝ :=
  h^2 / 8 * ((h^2 * x / (4*y)) / (1+y) - (-(h^2 * x / (4*y))) / (1+y)^2)

private theorem deriv_low (h x : ℝ) : HasDerivAt (low h) (rate h x (radius h x)) x :=
  let g := (deriv_radius h x).const_add 1
  let nz := (rad_plus_pos h x).ne'
  ((g.log nz).fun_sub (g.fun_inv nz)).const_mul (h^2 / 8)

private theorem rate_eq {h x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (he : y^2 = 1 + h^2*x^2/4) :
    rate h x y = (1/y - 1 + h^2*x^2/8) / x^3 := by
  unfold rate
  field_simp
  linear_combination (-4 * ((h^2*x^2 + 4*(y^2 - 1))*(2+y)-4*(1+y)^2*y)) * he

private theorem deriv_density_low (h x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (low h) (density h x) x :=
  (deriv_low h x).congr_deriv (by
    rw [rate_eq hx.1 (radius_pos h x) (radius_sq h x), density, ite_eq_left hx.2])

private theorem density_low_nonneg (h x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 ≤ density h x := by
  rw [density, ite_eq_left hx.2, ← rate_eq hx.1 (radius_pos h x) (radius_sq h x)]
  exact
    let hx' := hx.1
    let hr := radius_pos h x
    mul_nonneg (by positivity)
      (sub_nonneg.mpr (le_trans
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))
        (by positivity)))

private theorem low_cont (h : ℝ) : ContinuousOn (low h) (Icc 0 1) :=
  fun x _ => (deriv_low h x).continuousAt.continuousWithinAt

private theorem low_int (h : ℝ) : IntervalIntegrable (density h) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (intervalIntegral.integrableOn_deriv_of_nonneg (low_cont h) (deriv_density_low h)
      (density_low_nonneg h))

private theorem low_eq (h : ℝ) :
    ∫ x in (0 : ℝ)..1, density h x = low h 1 - low h 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (low_cont h)
    (deriv_density_low h) (low_int h)

private theorem deriv_density_high (h x : ℝ) (hx : x ∈ Ici (1 : ℝ)) :
    HasDerivAt (high h) (density h x) x :=
  let pos : 0 < x := zero_lt_one.trans_le hx
  ((deriv_low h x).fun_sub ((Real.hasDerivAt_log pos.ne').const_mul (h^2/8))).congr_deriv
    (by
      rw [rate_eq pos (radius_pos h x) (radius_sq h x), density, ite_eq_right (not_lt_of_ge hx)]
      field_simp
      ring)

private theorem density_high_nonpos (h x : ℝ) (hx : x ∈ Ioi (1 : ℝ)) :
    density h x ≤ 0 := by
  rw [density, ite_eq_right (not_lt_of_ge (mem_Ioi.mp hx).le), add_zero]
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((div_le_one (radius_pos h x)).mpr (radius_ge h x)))
    (pow_nonneg (zero_le_one.trans (mem_Ioi.mp hx).le) _)

private theorem ratio_repr (h x : ℝ) (hx : 0 < x) :
    x⁻¹ + Real.sqrt ((x⁻¹)^2 + (h/2)^2) = (1 + radius h x) / x := by
  rw [add_div, one_div]
  rw [radius, show x⁻¹ ^ 2 + (h / 2) ^ 2 = (1 + h ^ 2 * x ^ 2 / 4) / x ^ 2 by
    field_simp
    ring, Real.sqrt_div' _ (sq_nonneg x), Real.sqrt_sq hx.le]

private theorem ratio_limit {h : ℝ} (hh : 0 < h) :
    Tendsto (fun x : ℝ => (1 + radius h x) / x) atTop (𝓝 (h/2)) :=
  let u : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  let s := u.add (((u.pow 2).add (tendsto_const_nhds (x := (h/2)^2))).sqrt)
  by simpa only [zero_pow (two_ne_zero (α := ℕ)), zero_add,
     Real.sqrt_sq (show 0 ≤ h / 2 from by positivity)] using
       s.congr' ((eventually_gt_atTop 0).mono (ratio_repr h))

private theorem high_repr (h x : ℝ) (hx : 0 < x) :
    h^2 / 8 * (Real.log ((1 + radius h x) / x) - x⁻¹ / ((1 + radius h x) / x))
        = high h x := by
  rw [Real.log_div (rad_plus_pos h x).ne' hx.ne', high, low]
  rw [div_div_eq_mul_div, inv_mul_cancel₀ hx.ne', one_div]
  ring

private theorem high_limit {h : ℝ} (hh : 0 < h) :
    Tendsto (high h) atTop (𝓝 (h^2 / 8 * Real.log (h/2))) :=
  let u : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  let s := ratio_limit hh
  let nz : h/2 ≠ 0 := (half_pos hh).ne'
  let v := ((s.log nz).sub (u.div s nz)).const_mul (h^2 / 8)
  by simpa only [zero_div, sub_zero] using v.congr' ((eventually_gt_atTop 0).mono (high_repr h))

theorem integrable_density {h : ℝ} (hh : 0 < h) :
    IntegrableOn (density h) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (low_int h)).union
    (integrableOn_Ioi_deriv_of_nonpos' (deriv_density_high h)
      (density_high_nonpos h) (high_limit hh))

/-- The exact midpoint Fourier integral, including the constant term. -/
theorem value_eq {h : ℝ} (hh : 0 < h) :
    value h = h^2 / (4 * Real.pi) * (Real.log (h / 4) + 1/2) :=
  combine hh (low_int h)
    (integrableOn_Ioi_deriv_of_nonpos' (deriv_density_high h)
      (density_high_nonpos h) (high_limit hh))
    (low_eq h)
    (integral_Ioi_of_hasDerivAt_of_nonpos' (deriv_density_high h)
      (density_high_nonpos h) (high_limit hh))

end K3.Green

#print axioms K3.Green.integrable_density
#print axioms K3.Green.value_eq
