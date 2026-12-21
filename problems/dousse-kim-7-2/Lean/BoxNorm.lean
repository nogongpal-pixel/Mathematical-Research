import BoxDeriv
import Geometric
import Major

/-!
Analytic estimates from the finite recurrence. The first term (r = 0)
uses the full geometric sum. For r > 0 each unit-circle monomial is
bounded in norm by one. At z = 1 all terms are nonnegative and the
single term r = 0 yields the factorial lower bound.
-/

namespace DK72
open Finset
noncomputable section

private theorem weight_norm (n r : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖logWeight n r z‖ ≤ Major.W n (2*‖∑ j ∈ range n, z^(j+1)‖) r := by
  by_cases h : r = 0 <;> simp [logWeight, Major.W, h]
  · simpa [norm_mul] using norm_add_le (1:ℂ) (2*∑ j ∈ range n, z^(j+1))
  · split
    · have t := norm_sum_le (range n) (fun j => z^((r+1)*(j+1)))
      simp [norm_pow, hz] at t
      refine (norm_add_le _ _).trans ?_
      simpa [norm_mul] using mul_le_mul_of_nonneg_left t (show (0:ℝ) ≤ 2 by norm_num)
    · simp

theorem boxEval_norm (m n : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖boxEval m n z‖ ≤ Major.A n (2*‖∑ j ∈ range n, z^(j+1)‖) m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero => simp [Major.A, Major.R, Major.E, PowerSeries.coeff_zero_eq_constantCoeff, (QProof.Tail.B_init n).1]
    | succ m =>
      have h := congrArg norm (box_log_deriv m n z)
      rw [norm_mul, ← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ] at h
      rw [← mul_le_mul_iff_right₀ (show 0 < (m : ℝ)+1 by positivity), h, Major.recA]
      refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
      rw [norm_mul]
      exact mul_le_mul (ih _ (by omega)) (weight_norm n r z hz) (norm_nonneg _)
        ((norm_nonneg _).trans (ih _ (by omega)))

theorem boxEval_exp_norm (m n : ℕ) (hn : 0<n) (θ : ℝ) :
    ‖boxEval m n (Complex.exp (θ*Complex.I))‖ ≤ Major.A n (2*(n:ℝ)*phi n θ) m := by
  have hz : ‖Complex.exp (θ*Complex.I)‖ = 1 := by simp
  have e : 2*(n:ℝ)*phi n θ = 2*‖∑ j ∈ range n, (Complex.exp (θ*Complex.I))^(j+1)‖ := by
    rw [phi, mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  exact e.symm ▸ boxEval_norm m n _ hz

private theorem weight_one (n r : ℕ) :
    logWeight n r 1 = ((Major.W n (2*(n:ℝ)) r : ℝ) : ℂ) := by
  by_cases e : r = 0 <;> simp [logWeight, Major.W, e]
  split <;> simp

theorem boxEval_lower (m n : ℕ) :
    (2*(n:ℝ))^m / m.factorial ≤ (boxEval m n 1).re := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ m =>
      have h := congrArg Complex.re (box_log_deriv m n 1)
      simp only [Complex.re_sum, weight_one, Complex.mul_re, Complex.add_re, Complex.natCast_re,
        Complex.one_re, Complex.add_im, Complex.natCast_im, Complex.one_im, zero_add, zero_mul,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h
      rw [← mul_le_mul_iff_right₀ (show 0 < (m : ℝ)+1 by positivity), h]
      have nn (r : ℕ) : 0 ≤ (boxEval (m-r) n 1).re :=
        (by positivity : 0 ≤ (2*(n:ℝ))^(m-r) / ((m-r).factorial:ℝ)).trans (ih _ (by omega))
      have nnW (r : ℕ) : 0 ≤ Major.W n (2*(n:ℝ)) r :=
        by unfold Major.W; split_ifs <;> positivity
      refine le_trans ?_ (single_le_sum (f := fun x => (boxEval (m-x) n 1).re * Major.W n (2*(n:ℝ)) x)
        (fun r _ => mul_nonneg (nn r) (nnW r)) (mem_range.mpr (Nat.succ_pos m)))
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ, Major.W, if_true,
        Nat.sub_zero, ← mul_div_assoc, mul_div_mul_left _ _ (show (m:ℝ)+1 ≠ 0 by positivity)]
      rw [← div_mul_eq_mul_div]
      exact mul_le_mul (ih m (Nat.lt_succ_self m)) (le_add_of_nonneg_left zero_le_one)
        (by positivity) (nn 0)

end
end DK72

