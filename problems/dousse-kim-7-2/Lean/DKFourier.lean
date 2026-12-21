import QProof.Gauss
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Fourier inversion of the central second difference for the DK rectangle. -/
namespace DK72
open Polynomial Finset MeasureTheory Real
noncomputable section

/-- Real part of the generating polynomial after modulation at frequency d. -/
def projection (P : ℕ[X]) (d : ℕ) (θ : ℝ) : ℝ :=
  (Complex.exp (-(d : ℂ)*θ*Complex.I) *
    P.eval₂ (Nat.castRingHom ℂ) (Complex.exp (θ*Complex.I))).re

theorem projection_monomial (k a d : ℕ) (θ : ℝ) :
    projection (monomial k a) d θ = (a:ℝ) * cos (((k:ℝ) - d) * θ) := by
  rw [projection, eval₂_monomial, ← Complex.exp_nat_mul, mul_left_comm, ← Complex.exp_add]
  have h : -(d:ℂ)*θ*Complex.I + k*((θ:ℂ)*Complex.I) = (((k:ℝ)-d)*θ : ℝ) * Complex.I := by push_cast; ring
  rw [h, show (Nat.castRingHom ℂ) a = (a:ℂ) by rfl, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem projection_add (P Q : ℕ[X]) (d : ℕ) (θ : ℝ) :
    projection (P+Q) d θ = projection P d θ + projection Q d θ := by
  simp only [projection, eval₂_add, mul_add, Complex.add_re]

theorem projection_continuous (P : ℕ[X]) (d : ℕ) : Continuous (projection P d) := by
  induction P using Polynomial.induction_on'
  rename_i P Q hp hq
  · simpa only [← projection_add] using hp.add hq
  rename_i k a
  have eq : projection (monomial k a) d = fun θ => (a:ℝ) * cos (((k:ℝ)-d)*θ) := funext (projection_monomial k a d)
  rw [eq]; fun_prop

theorem projection_integrable (P : ℕ[X]) (d : ℕ) (a b : ℝ) :
    IntervalIntegrable (projection P d) volume a b := by
  exact (projection_continuous P d).intervalIntegrable a b

theorem cos_int_freq (k d : ℕ) :
    (∫ θ in (0 : ℝ)..π, cos (((k : ℝ)-d)*θ)) = if k=d then π else 0 := by
  by_cases he : k = d
  · simp [he]
  have hne : (k:ℝ)-d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast he)
  rw [if_neg he, intervalIntegral.integral_comp_mul_left _ hne, integral_cos]
  simp [sub_mul, sin_sub]

theorem projection_integral (P : ℕ[X]) (d : ℕ) :
    (∫ θ in (0:ℝ)..π, projection P d θ) = π * P.coeff d := by
  induction P using Polynomial.induction_on'
  rename_i P Q hp hq
  simp only [projection_add, coeff_add, Nat.cast_add]
  · rw [intervalIntegral.integral_add (projection_integrable P d _ _) (projection_integrable Q d _ _), hp, hq, mul_add]
  rename_i k a
  simp only [projection_monomial, intervalIntegral.integral_const_mul, cos_int_freq, coeff_monomial]
  split <;> simp [mul_comm]

private theorem weight_cos (x θ : ℝ) :
    4 * sin (θ/2)^2 * cos x = 2*cos x - cos (x+θ) - cos (x-θ) := by
  have e := Real.cos_two_mul (θ/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at e
  rw [sin_sq, Real.cos_add, Real.cos_sub, e]
  ring

theorem projection_weight (P : ℕ[X]) (d : ℕ) (hd : 0 < d) (θ : ℝ) :
    4 * sin (θ/2)^2 * projection P d θ =
      2 * projection P d θ - projection P (d-1) θ - projection P (d+1) θ := by
  induction P using Polynomial.induction_on'
  rename_i P Q hp hq
  simp only [projection_add, mul_add, hp, hq]
  · ring
  rename_i k a
  simp only [projection_monomial, Nat.cast_sub hd, Nat.cast_one, Nat.cast_add]
  have plus : ((k:ℝ) - (d-1:ℝ)) * θ = ((k:ℝ)-d)*θ+θ := by ring
  have minus : ((k:ℝ) - (d+1:ℝ)) * θ = ((k:ℝ)-d)*θ-θ := by ring
  rw [plus, minus, mul_left_comm, weight_cos]
  ring

theorem fourier_extraction (m n d : ℕ) (hd : 0 < d) :
    (∫ θ in (0 : ℝ)..π, 4 * sin (θ/2)^2 *
      (Complex.exp (-(d : ℂ)*θ*Complex.I) *
        (box m n).eval₂ (Nat.castRingHom ℂ) (Complex.exp (θ*Complex.I))).re) =
    π * (2*(F m n d : ℝ) - F m n (d-1) - F m n (d+1)) := by
  change (∫ θ in (0 : ℝ)..π, 4 * sin (θ/2)^2 * projection (box m n) d θ) = _
  simp only [projection_weight (box m n) d hd]
  have hint := fun i => projection_integrable (box m n) i 0 π
  have h2 := (hint d).const_mul 2
  rw [intervalIntegral.integral_sub (h2.sub (hint (d-1))) (hint (d+1)), intervalIntegral.integral_sub h2 (hint (d-1)), intervalIntegral.integral_const_mul]
  simp only [projection_integral, box_coeff]
  ring

end
end DK72
