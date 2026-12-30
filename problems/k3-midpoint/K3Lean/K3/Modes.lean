import K3.Green
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Fourier modes of the regularized Green function

These pointwise identities differentiate with respect to the tangential
coordinate v. No derivative is interchanged with an improper integral.
-/

noncomputable section
namespace K3.Modes

def lam (h ξ : ℝ) : ℝ := 2 * Real.arsinh (h * ξ / 2)

def amp (h ξ : ℝ) (j : ℕ) : ℝ :=
  (1 / Green.radius h ξ) * Real.exp (-(j : ℝ) * lam h ξ)

def cutoff (ξ : ℝ) : ℝ := if ξ < 1 then ξ^2 / 2 else 0

def mode (h ξ : ℝ) (j : ℕ) (v : ℝ) : ℝ :=
  (amp h ξ j * Real.cos (v * ξ) - 1 + j * h * ξ -
     ((j * h)^2 - v^2 - h^2/4) * cutoff ξ) / ξ^3

def dMode (h ξ : ℝ) (j : ℕ) (v : ℝ) :=
  (amp h ξ j * (-Real.sin (v * ξ) * ξ) + 2 * v * cutoff ξ) / ξ^3

private theorem mul_deriv (ξ v : ℝ) :
    HasDerivAt (fun v => v * ξ) ξ v :=
  ((hasDerivAt_id' v).mul_const ξ).congr_deriv (one_mul ξ)

theorem derivative (h ξ : ℝ) (j : ℕ) (v : ℝ) :
    HasDerivAt (mode h ξ j) (dMode h ξ j v) v :=
  let g := (((mul_deriv ξ v).cos.const_mul (amp h ξ j)).sub_const 1).add_const (j * h * ξ)
  let p := (((hasDerivAt_pow 2 v).const_sub ((j * h)^2)).sub_const (h^2/4)).mul_const (cutoff ξ)
  ((g.fun_sub p).div_const (ξ^3)).congr_deriv (by
    unfold dMode
    ring)

theorem deriv2 (h ξ : ℝ) (j : ℕ) (v : ℝ) :
    deriv (deriv (mode h ξ j)) v =
      (-(ξ^2) * amp h ξ j * Real.cos (v * ξ) + 2 * cutoff ξ) / ξ^3 := by
  rw [show deriv (mode h ξ j) = dMode h ξ j from funext fun w => (derivative h ξ j w).deriv]
  exact
    let g := (((mul_deriv ξ v).sin.fun_neg).mul_const ξ).const_mul (amp h ξ j)
    let p := ((hasDerivAt_id' v).const_mul 2).mul_const (cutoff ξ)
    (((g.fun_add p).div_const (ξ^3)).congr_deriv (by ring)).deriv

theorem cosh_lam (h ξ : ℝ) :
    Real.cosh (lam h ξ) = 1 + h^2 * ξ^2 / 2 := by
  rw [lam, Real.cosh_two_mul, Real.cosh_arsinh, Real.sinh_arsinh,
    Real.sq_sqrt (by positivity)]
  ring

theorem sinh_lam (h ξ : ℝ) :
    (1 / Green.radius h ξ) * Real.sinh (lam h ξ) = h * ξ := by
  rw [lam, Real.sinh_two_mul, Real.cosh_arsinh, Real.sinh_arsinh,
    show (h*ξ/2)^2 = h^2*ξ^2/4 by ring, Green.radius]
  field_simp

private theorem expNeg (z : ℝ) : Real.exp (-z) = Real.cosh z - Real.sinh z := by
  rw [Real.cosh_eq, Real.sinh_eq]
  ring

theorem amp_zero (h ξ : ℝ) : amp h ξ 0 = 1 / Green.radius h ξ := by simp [amp]

theorem amp_one (h ξ : ℝ) :
    amp h ξ 1 = amp h ξ 0 * (1 + h^2 * ξ^2 / 2) - h * ξ := by
  rw [amp_zero, amp, Nat.cast_one, neg_one_mul, expNeg, mul_sub, cosh_lam, sinh_lam]

theorem amp_succ (h ξ : ℝ) (j : ℕ) :
    amp h ξ (j+1) = amp h ξ j * Real.exp (-lam h ξ) := by
  rw [amp, amp, Nat.cast_add, Nat.cast_one, neg_add, add_mul, neg_one_mul, Real.exp_add, mul_assoc]

theorem amp_back (h ξ : ℝ) (j : ℕ) :
    amp h ξ j = amp h ξ (j+1) * Real.exp (lam h ξ) := by
  rw [amp_succ, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

private theorem expSum (h ξ : ℝ) :
    Real.exp (-lam h ξ) + Real.exp (lam h ξ) = 2 + h^2 * ξ^2 := by
  have hc := cosh_lam h ξ
  rw [Real.cosh_eq] at hc
  linear_combination 2 * hc

theorem amp_two (h ξ : ℝ) (j : ℕ) :
    amp h ξ (j+2) = amp h ξ (j+1) * (2 + h^2 * ξ^2) - amp h ξ j := by
  rw [← expSum, mul_add, ← amp_back h ξ j, ← amp_succ h ξ (j+1), add_sub_cancel_right]

/-- Each regularized mode has vanishing mixed Laplacian in the interior. -/
theorem interior {h ξ : ℝ} (hh : 0 < h) (hx : 0 < ξ) (j : ℕ) (v : ℝ) :
    deriv (deriv (mode h ξ (j+1))) v +
      (mode h ξ (j+2) v - 2 * mode h ξ (j+1) v + mode h ξ j v) / h^2 = 0 := by
  rw [deriv2, mode, mode, mode, amp_two, Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  field_simp
  ring

/-- On the reflecting boundary the remaining forcing is the cosine difference quotient. -/
theorem ghost {h ξ : ℝ} (hh : 0 < h) (hx : 0 < ξ) (v : ℝ) :
    deriv (deriv (mode h ξ 0)) v + 2 * (mode h ξ 1 v - mode h ξ 0 v) / h^2 =
      2 * (1 - Real.cos (v * ξ)) / (h * ξ^2) := by
  rw [deriv2, mode, mode, amp_one, Nat.cast_zero, Nat.cast_one]
  field_simp
  ring

theorem mode_zero (h ξ : ℝ) : mode h ξ 0 0 = Green.density h ξ := by
  simp [mode, amp_zero, Green.density, cutoff]
  split
  all_goals ring

theorem midpoint_integrable {h : ℝ} (hh : 0 < h) :
    MeasureTheory.IntegrableOn (fun ξ => mode h ξ 0 0) (Set.Ioi 0) := by
  simp_rw [mode_zero]
  exact Green.integrable_density hh

/-- Equation (3) specialized to the origin, with the exact constant from Appendix B. -/
theorem midpoint_value {h : ℝ} (hh : 0 < h) :
    (2 / Real.pi) * (∫ ξ in Set.Ioi (0 : ℝ), mode h ξ 0 0) =
      h^2 / (4 * Real.pi) * (Real.log (h / 4) + 1/2) := by
  simp_rw [mode_zero]
  exact Green.value_eq hh

end K3.Modes

#print axioms K3.Modes.interior
#print axioms K3.Modes.ghost
#print axioms K3.Modes.midpoint_integrable
#print axioms K3.Modes.midpoint_value
