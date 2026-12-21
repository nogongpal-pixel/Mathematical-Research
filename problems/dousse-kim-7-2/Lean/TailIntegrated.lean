import TailIntegral
import DKFourier
import QProof.TailUniform
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace DK72
open Real MeasureTheory Finset QProof.Tail Polynomial
noncomputable section

private theorem origin_nonneg (P : ℕ[X]) (d : ℕ) : 0 ≤ projection P d 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => exact (projection_add p q d 0).symm ▸ add_nonneg hp hq
  | monomial k a => simp [projection_monomial]

private theorem tailCut (m n : ℕ) (hn : 100 ≤ n) :
    ((l₂ m:ℝ)/2)/(n:ℝ) ≤ π := by
  have hn' : (100:ℝ) ≤ n := by exact_mod_cast hn
  have hl : (l₂ m:ℝ) ≤ 11 := by exact_mod_cast (show l₂ m ≤ 11 by unfold l₂; split <;> decide)
  rw [div_le_iff₀ (by positivity)]
  linarith only [hl, hn', mul_le_mul_of_nonneg_right pi_gt_three.le (Nat.cast_nonneg n)]

private def tailWeight (m n s : ℕ) : ℝ := (m.choose s : ℝ) * (B n s : ℝ) / (2*(n:ℝ))^s

private theorem weight_nonneg (m n s : ℕ) : 0 ≤ tailWeight m n s :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)

private theorem cast_term (m n s : ℕ) :
    (QProof.Tail.term m n s : ℝ) = tailWeight m n s * (Tq m n (m-s):ℝ) := by
  unfold QProof.Tail.term tailWeight
  push_cast
  ring

private theorem weighted_pointwise
    (g φ : ℝ → ℝ) (m n : ℕ) (C : ℝ)
    (h : ∀ θ, |g θ| ≤ C * ∑ s ∈ range (m+1), tailWeight m n s * φ θ^(m-s)) (θ : ℝ) :
    |4*sin (θ/2)^2 * g θ| ≤
      C * ∑ s ∈ range (m+1), tailWeight m n s * (4*sin (θ/2)^2 * φ θ^(m-s)) := by
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 4*sin (θ/2)^2 by positivity)]
  refine (mul_le_mul_of_nonneg_left (h θ) (by positivity)).trans_eq ?_
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

private theorem weighted_integral
    (g φ : ℝ → ℝ) (m n : ℕ) (C A : ℝ)
    (hg : Continuous g) (hc : Continuous φ) (ha : A ≤ π)
    (h : ∀ θ, |g θ| ≤ C * ∑ s ∈ range (m+1), tailWeight m n s * φ θ^(m-s)) :
    |∫ θ in A..π, 4*sin (θ/2)^2 * g θ| ≤
      C * ∑ s ∈ range (m+1), tailWeight m n s *
        (∫ θ in A..π, 4*sin (θ/2)^2 * φ θ^(m-s)) := by
  let f := fun (s : ℕ) (θ : ℝ) => tailWeight m n s * (4*sin (θ/2)^2 * φ θ^(m-s))
  have cf (s : ℕ) : Continuous (f s) := by unfold f; fun_prop
  have hi (s : ℕ) (_ : s ∈ range (m+1)) : IntervalIntegrable (f s) volume A π :=
    (cf s).intervalIntegrable _ _
  have cs : Continuous (fun θ => C * ∑ s ∈ range (m+1), f s θ) :=
    continuous_const.mul (continuous_finset_sum _ fun i _ => cf i)
  have cg : Continuous (fun θ : ℝ => |4*sin (θ/2)^2 * g θ|) := by fun_prop
  have h₁ := intervalIntegral.integral_mono_on (μ := volume) ha
    (cg.intervalIntegrable _ _) (cs.intervalIntegrable _ _)
    (fun θ _ => weighted_pointwise g φ m n C h θ)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum hi] at h₁
  simpa only [f, intervalIntegral.integral_const_mul] using
    (intervalIntegral.abs_integral_le_integral_abs ha).trans h₁

private theorem collect_bound (m n : ℕ) {φ : ℝ → ℝ} (A : ℝ)
    (ht : ∀ w : ℕ, (n:ℝ)^3 * (∫ x in A..π, 4*sin (x/2)^2 * φ x^w) ≤ (Tq m n w : ℝ)) :
    (n:ℝ)^3 * (∑ s ∈ range (m+1), tailWeight m n s *
      (∫ θ in A..π, 4*sin (θ/2)^2 * φ θ^(m-s))) ≤ (V m n : ℝ) := by
  rw [Finset.mul_sum, V, Rat.cast_sum]
  refine sum_le_sum fun s _ => ?_
  rw [cast_term, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (ht _) (weight_nonneg _ _ _)

/-- Combine the frequency estimates by integrating the pointwise majorant
and moving the finite sum outside the integral. -/
theorem tail_integrated (m n d : ℕ) (hn : 100 ≤ n) {φ : ℝ → ℝ} (hc : Continuous φ)
    (hφ : ∀ x ∈ Set.Ioc 0 π, 0 ≤ φ x ∧ φ x ≤ 1/((n:ℝ)*sin (x/2)))
    (h : ∀ θ, |projection (box m n) d θ| ≤ projection (box m n) d 0 *
        ∑ s ∈ range (m+1), ((m.choose s : ℝ) * (B n s : ℝ) / (2*(n:ℝ))^s) * φ θ^(m-s)) :
    (n:ℝ)^3 * |∫ θ in ((l₂ m:ℝ)/2)/(n:ℝ)..π, 4*sin (θ/2)^2 * projection (box m n) d θ|
      ≤ projection (box m n) d 0 * (V m n : ℝ) := by
  have h₁ := weighted_integral (projection (box m n) d) φ m n
    (projection (box m n) d 0) _ (projection_continuous _ _) hc (tailCut m n hn) h
  have h₂ := collect_bound m n _ (φ:=φ) (fun w => tail_integral m w hn hc hφ)
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (n:ℝ)^3)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h₂ (origin_nonneg _ _)

end
end DK72
