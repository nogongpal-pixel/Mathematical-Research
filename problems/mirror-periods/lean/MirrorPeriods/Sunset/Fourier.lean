module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Tactic.Ring

/-!
# Orthogonality and the moments of one rotating summand
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology
open Real

open scoped ComplexConjugate

abbrev Phase := AddCircle (1 : ℝ)

abbrev angular : Measure Phase := AddCircle.haarAddCircle

def step (t : Phase) : ℂ := AddCircle.toCircle t

theorem norm_step (t : Phase) : ‖step t‖ = 1 := Circle.norm_coe _

@[fun_prop] theorem continuous_step : Continuous step :=
  continuous_induced_dom.comp AddCircle.continuous_toCircle

theorem step_add (s t : Phase) : step (s+t) = step s * step t := by
  simp only [step, AddCircle.toCircle_add, Circle.coe_mul]

theorem step_pow (k : ℕ) (t : Phase) : step t ^ k = fourier (k:ℤ) t := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, Nat.cast_succ, fourier_add, fourier_one, step]

theorem orthogonal (k l : ℕ) :
    ∫ t, step t ^ k * conj (step t ^ l) ∂angular = if k = l then 1 else 0 := by
  simp only [step_pow, ← fourier_neg, ← fourier_add]
  by_cases e : k = l
  · simp [e]
  · rw [ite_eq_right e, ← sub_eq_add_neg]
    exact integral_eq_zero_of_add_right_eq_neg
      (fourier_add_half_inv_index (sub_ne_zero.mpr (Nat.cast_injective.ne e)) zero_lt_one)

theorem parseval (s : Finset ℕ) (c : ℕ → ℂ) :
    ∫ t, ‖∑ k ∈ s, step t ^ k * c k‖ ^ 2 ∂angular = ∑ k ∈ s, ‖c k‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [← integral_complex_ofReal, Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj',
    map_sum, map_mul, sum_mul, mul_sum]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun l hl => ?_
    rw [integral_finsetSum]
    · simp only [mul_mul_mul_comm _ (c _) (conj _) _, integral_mul_const, orthogonal,
        ite_mul, one_mul, zero_mul, sum_ite_eq', ite_eq_left hl]
    · exact fun _ _ => Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (.of_compactSpace _)
  · exact fun _ _ => Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (.of_compactSpace _)

theorem rotated (m : ℕ) (a b : ℂ) :
    (∫ t, ‖step t * a + b‖ ^ (2*m) ∂angular) =
    ∑ k ∈ range (m+1), (m.choose k : ℝ)^2 * ‖a‖ ^ (2*k) * ‖b‖ ^ (2*(m-k)) := by
  let c (k : ℕ) := a^k * b^(m-k) * (m.choose k : ℂ)
  refine Eq.trans ?_ ((parseval (range (m+1)) c).trans ?_)
  · refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [mul_comm 2 m, pow_mul, ← norm_pow, add_pow, mul_pow, c, mul_assoc]
  · refine sum_congr rfl fun k _ => ?_
    simp only [c, norm_mul, norm_pow, Complex.norm_natCast, mul_pow, ← pow_mul]
    ring

end MirrorPeriods.Sunset
