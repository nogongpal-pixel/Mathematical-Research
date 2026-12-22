import Base
namespace Hook
theorem log_five : Real.log ((1 + Real.sqrt 5)/2) < 1/2 := by
  apply (Real.log_lt_iff_lt_exp (by positivity)).mpr
  refine lt_of_lt_of_le ?_ (Real.quadratic_le_exp_of_nonneg (by norm_num))
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

theorem log_eight : Real.log (1 + Real.sqrt 2) / 2 < 9/19 := by
  rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply (Real.log_lt_iff_lt_exp (by positivity)).mpr
  rw [mul_two, Real.exp_add, ← sq]
  have hb := Real.quadratic_le_exp_of_nonneg (show 0 ≤ (9:ℝ)/19 by norm_num)
  refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by norm_num) hb 2)
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

end Hook
