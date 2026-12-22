import A3.Independent
import A3.Rational
import Mathlib.LinearAlgebra.LinearIndependent.Defs

namespace A3.Alphabet

open MvPolynomial
noncomputable section

private def other (i : Fin 9) : Poly :=
  ∏ k : Fin 9, if k = i then 1 else polyLetter k

private theorem den_factor (i : Fin 9) : denominator = polyLetter i * other i := by
  have eq (k : Fin 9) : polyLetter k = (if k = i then polyLetter k else 1) *
      (if k = i then 1 else polyLetter k) := by
    by_cases hi : k = i <;> simp [hi]
  have prod := Finset.prod_congr (Eq.refl (Finset.univ : Finset (Fin 9))) (fun k _ => eq k)
  simpa only [denominator, other, Finset.prod_mul_distrib, Finset.prod_ite_eq',
    Finset.mem_univ, if_true] using prod

private def linNum (c : Fin 9 → ℚ) (r : Fin 3) : Poly :=
  ∑ i, pderiv r (polyLetter i) * other i * C (c i)

private theorem evaluate_linNum {R : Type} [Field R] (f : Poly →+* R)
    (hf : ∀ i, f (polyLetter i) ≠ 0) (c : Fin 9 → ℚ) (r : Fin 3) :
    f (linNum c r) = f denominator *
      ∑ i, f (pderiv r (polyLetter i)) / f (polyLetter i) * f (C (c i)) := by
  simp only [linNum, map_sum, Finset.mul_sum, map_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [den_factor i, map_mul, ← mul_assoc, mul_right_comm (f (polyLetter i)), mul_div_cancel₀ _ (hf i)]

private theorem all_ne (i : Fin 9) : algebraMap Poly K (polyLetter i) ≠ 0 := by
  have h : eval (fun _ => 2) (polyLetter i) ≠ 0 := by
    fin_cases i <;> norm_num [polyLetter]
  exact fun he => h (by rw [IsFractionRing.to_map_eq_zero_iff.mp he, map_zero])

/-- Every rational linear relation in the generic field specializes
    at every regular point after clearing the common denominator. -/
theorem rationalDlog_independent (c : Fin 9 → ℚ)
    (h : ∀ r : Fin 3, ∑ i : Fin 9, rationalDlog i r * algebraMap Poly K (C (c i)) = 0) :
    c = 0 := by
  have e (r : Fin 3) : linNum c r = 0 := by
    rw [← IsFractionRing.to_map_eq_zero_iff (K := K), evaluate_linNum _ all_ne]
    exact mul_eq_zero_of_right _ (h r)
  refine dlog_independent c (fun a ha r => ?_)
  have hr := evaluate_linNum (eval a) ha c r
  rw [e, map_zero] at hr
  simpa only [dlog, eval_C] using (mul_eq_zero_iff_left ((denominator_ne_iff a).mpr ha)).mp hr.symm

/-- The nine letters are linearly independent over the constant field. -/
theorem rationalDlog_linearIndependent : LinearIndependent ℚ rationalDlog := by
  refine Fintype.linearIndependent_iff.mpr (fun c h i => ?_)
  refine congrFun (rationalDlog_independent c (fun r => ?_)) i
  have scalar (x : ℚ) : algebraMap Poly K (C x) = algebraMap ℚ K x := by
    rw [IsScalarTower.algebraMap_apply ℚ Poly K, show algebraMap ℚ Poly = C from MvPolynomial.algebraMap_eq ..]
  simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Algebra.smul_def, scalar, mul_comm]
    using congrFun h r

end
end A3.Alphabet
