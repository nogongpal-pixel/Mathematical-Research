import Jha.Defs
import Mathlib.Analysis.Complex.Liouville

/-! Holomorphy of the two summands on the open right half-plane. -/
namespace Jha

theorem D_ne (n : ℕ) : D n ≠ 0 := by
  exact pow_ne_zero _ (by exact ne_of_apply_ne Complex.re (by simp; positivity))

theorem den_ne (n : ℕ) (w : ℂ) (hw : 0 < w.re) : w + n + 1 ≠ 0 := by
  exact ne_of_apply_ne Complex.re (by simp; positivity)

theorem R_diff (n : ℕ) (w : ℂ) (hw : 0 < w.re) : DifferentiableAt ℂ (R n) w := by
  exact DifferentiableAt.div (by fun_prop) (by fun_prop)
    (mul_ne_zero (D_ne n) (pow_ne_zero 5 (den_ne n w hw)))

theorem U_diff (n : ℕ) (w : ℂ) (hw : 0 < w.re) : DifferentiableAt ℂ (U n) w := by
  induction n with
  | zero =>
    exact DifferentiableAt.div (by fun_prop) (by fun_prop)
      (pow_ne_zero 4 (ne_of_apply_ne Complex.re hw.ne'))
  | succ n ih => exact ih.mul (R_diff n w hw)

theorem F_diff (n : ℕ) (w : ℂ) (hw : 0 < w.re) : DifferentiableAt ℂ (F n) w := by
  exact ((differentiableAt_const (2 : ℂ) |>.mul differentiableAt_id).add_const (n : ℂ)).mul
    (U_diff n w hw)

theorem G_diff (n : ℕ) (w : ℂ) (hw : 0 < w.re) : DifferentiableAt ℂ (G n) w := by
  unfold G P
  exact DifferentiableAt.mul (by fun_prop) (U_diff n w hw)

end Jha
