import Jha.Defs

/-! A uniform geometric bound for the rational WZ kernel in the open right half-plane. -/

namespace Jha

private theorem factor_le {v z : ℂ} {k : ℝ} (hk : 1 ≤ k) (hi : v.im = z.im)
    (lo : -(k * z.re) ≤ v.re) (up : v.re ≤ k * z.re) :
    ‖v‖ ≤ k * ‖z‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (by linarith) (norm_nonneg _))
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply, hi, mul_add]
  refine add_le_add ?_ (le_mul_of_one_le_left (mul_self_nonneg _) (one_le_pow₀ hk))
  simpa only [← sq, mul_pow] using sq_le_sq' lo up

-- Relative to w + n + 1, the two negative shifts cost a factor of 2 each
-- and the three positive shifts cost a factor of 3 each.
private theorem R_bound (n : ℕ) (w : ℂ) (hw : 0 < w.re) :
    ‖R n w‖ ≤ 108 * (((n : ℝ) + 1) / (4 * n + 2)) ^ 5 := by
  simp only [R, D, norm_div, norm_mul, norm_neg, norm_pow]
  have hn1 : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    simpa using Complex.norm_of_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity)
  have hn2 : ‖4 * (n : ℂ) + 2‖ = 4 * (n : ℝ) + 2 := by
    simpa using Complex.norm_of_nonneg (show 0 ≤ 4 * (n : ℝ) + 2 by positivity)
  have hz : 0 < ‖w + n + 1‖ :=
    lt_of_lt_of_le (by simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]; positivity)
      (Complex.re_le_norm _)
  rw [hn1, hn2, div_pow, ← mul_div_assoc,
    ← mul_div_mul_right _ ((4 * (n : ℝ) + 2) ^ 5) (pow_ne_zero 5 hz.ne')]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine le_trans (b := ((n : ℝ) + 1) ^ 5 * (2 * ‖w + n + 1‖) * (2 * ‖w + n + 1‖) *
    (3 * ‖w + n + 1‖) * (3 * ‖w + n + 1‖) * (3 * ‖w + n + 1‖)) ?_ (le_of_eq (by ring))
  gcongr <;> apply factor_le <;> norm_num <;> linarith only [hw, Nat.cast_nonneg (α := ℝ) n]

/-- Uniform geometric decay after allowing for the exceptional first ratio. -/
theorem U_bound (n : ℕ) (w : ℂ) (hw : 0 < w.re) :
    ‖U n w‖ ≤ 8 * (1 / 2 : ℝ) ^ n / ‖w‖ ^ 4 := by
  induction n with
  | zero =>
    rw [U, norm_div, norm_one, norm_pow]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  | succ n ih =>
    rw [U, norm_mul]
    by_cases hn : n = 0
    · subst n
      have hR : ‖R 0 w‖ ≤ 4 := (R_bound 0 w hw).trans (by norm_num)
      simpa only [U, norm_div, norm_one, norm_pow, div_mul_eq_mul_div,
        one_mul, Nat.zero_add, pow_one, show (8 : ℝ) * (1 / 2) = 4 by norm_num] using
        mul_le_mul_of_nonneg_left hR (norm_nonneg (U 0 w))
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hq : ((n : ℝ) + 1) / (4 * n + 2) ≤ 1 / 3 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hR : ‖R n w‖ ≤ 1 / 2 := by
      refine (R_bound n w hw).trans ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hq 5) (by norm_num)).trans ?_)
      norm_num
    refine (mul_le_mul ih hR (norm_nonneg _) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, pow_succ _ n, mul_assoc]

end Jha
