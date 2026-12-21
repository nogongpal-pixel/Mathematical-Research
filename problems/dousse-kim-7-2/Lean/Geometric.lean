import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Geometric sum used for the minor arc bound of Dousse--Kim 7.2. -/

namespace DK72
open Finset Real

noncomputable def phi (n : ℕ) (θ : ℝ) :=
  ‖∑ j ∈ range n, (Complex.exp (θ*Complex.I))^(j+1)‖ / (n:ℝ)

theorem phi_cont (n : ℕ) : Continuous (phi n) := by
  unfold phi
  fun_prop

lemma chord_norm {x : ℝ} (h : x ∈ Set.Ioc 0 π) :
    ‖Complex.exp (x*Complex.I) - 1‖ = 2*sin (x/2) := by
  have hs := sin_pos_of_pos_of_lt_pi (by linarith [h.1] : 0 < x/2)
    (by linarith [h.2, pi_pos])
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im]
  have hc : cos x = 2*cos (x/2)^2 - 1 :=
    (congrArg cos (show x = 2*(x/2) by ring)).trans (cos_two_mul (x/2))
  linarith only [sin_sq_add_cos_sq x, sin_sq_add_cos_sq (x/2), hc]

private lemma sum_shift (z : ℂ) (n : ℕ) :
    (∑ j ∈ range n, z^(j+1)) * (z-1) = z * (z^n-1) := by
  simp only [pow_succ' z, ← Finset.mul_sum, mul_assoc, geom_sum_mul]

private lemma sum_norm (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) :
    ‖∑ j ∈ range n, z^(j+1)‖ * ‖z-1‖ ≤ 2 := by
  rw [← norm_mul, sum_shift, norm_mul, hz, one_mul]
  exact (norm_sub_le _ _).trans (by norm_num [norm_pow, hz])

theorem phi_estimate (n : ℕ) (hn : 0 < n) :
    ∀ x ∈ Set.Ioc 0 π, 0 ≤ phi n x ∧ phi n x ≤ 1 / ((n:ℝ) * sin (x/2)) := by
  intro x hx
  have hs := sin_pos_of_pos_of_lt_pi (by linarith [hx.1] : 0 < x/2)
    (by linarith [hx.2, pi_pos])
  have h := sum_norm _ (Complex.norm_exp_ofReal_mul_I x) n
  rw [chord_norm hx] at h
  unfold phi
  refine ⟨by positivity, ?_⟩
  field_simp
  linarith only [h]

end DK72

