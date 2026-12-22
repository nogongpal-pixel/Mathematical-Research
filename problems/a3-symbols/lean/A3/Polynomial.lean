import A3.Alphabet
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.CommRing

/-! The polynomial numerators really are obtained from partial derivatives
of the original alphabet. Vanishing on the complement of the polar divisor
implies vanishing everywhere after clearing denominators. -/
namespace A3.Alphabet

noncomputable section
open MvPolynomial

abbrev Poly := MvPolynomial (Fin 3) ℚ

def polyLetter : Fin 9 → Poly
  | 0 => X 0
  | 1 => X 1
  | 2 => X 2
  | 3 => 1 - X 0
  | 4 => 1 - X 1
  | 5 => 1 - X 2
  | 6 => 1 - X 0 * X 2
  | 7 => 1 - X 1 * X 2
  | 8 => 1 - X 0 - X 1 + X 0 * X 1 * X 2

def Regular (a : Fin 3 → ℚ) : Prop := ∀ i, eval a (polyLetter i) ≠ 0

theorem eval_letter (a : Fin 3 → ℚ) (i : Fin 9) :
    eval a (polyLetter i) = (letter (a 0) (a 1) (a 2) i).val := by
  fin_cases i <;> simp [polyLetter, letter]

theorem eval_du (a : Fin 3 → ℚ) (i : Fin 9) :
    eval a (pderiv 0 (polyLetter i)) = (letter (a 0) (a 1) (a 2) i).du := by
  fin_cases i <;> simp [polyLetter, letter, pderiv_X, mul_comm]

theorem eval_dv (a : Fin 3 → ℚ) (i : Fin 9) :
    eval a (pderiv 1 (polyLetter i)) = (letter (a 0) (a 1) (a 2) i).dv := by
  fin_cases i <;> simp [polyLetter, letter, pderiv_X, mul_comm]

theorem eval_dw (a : Fin 3 → ℚ) (i : Fin 9) :
    eval a (pderiv 2 (polyLetter i)) = (letter (a 0) (a 1) (a 2) i).dw := by
  fin_cases i <;> simp [polyLetter, letter, pderiv_X]

/-- Common denominator for all logarithmic two-forms. -/
def denominator : Poly := ∏ i, polyLetter i

theorem denominator_ne_iff (a : Fin 3 → ℚ) : eval a denominator ≠ 0 ↔ Regular a := by
  simp [denominator, Regular, Finset.prod_ne_zero_iff]

private theorem den_ne : denominator ≠ 0 := by
  have h : Regular (fun _ => 2) := by
    intro i
    fin_cases i <;> norm_num [polyLetter]
  exact fun he => ((denominator_ne_iff _).mpr h) (by rw [he, map_zero])

/-- Unscaled exterior minor of the two ordinary derivative vectors. -/
def polyMinor (p : Plane) (i j : Fin 9) : Poly :=
  let m := fun r s : Fin 3 =>
    pderiv r (polyLetter i) * pderiv s (polyLetter j) -
    pderiv s (polyLetter i) * pderiv r (polyLetter j)
  match p with
  | .uv => m 0 1
  | .uw => m 0 2
  | .vw => m 1 2

def polyColumn (p : Plane) (i j : Fin 9) : Poly :=
  let z := fun k => if k = i ∨ k = j then 1 else polyLetter k
  polyMinor p i j * (z 0 * z 1 * z 2 * z 3 * z 4 * z 5 * z 6 * z 7 * z 8)

theorem eval_column (a : Fin 3 → ℚ) (p : Plane) (i j : Fin 9) :
    eval a (polyColumn p i j) = column p (a 0) (a 1) (a 2) i j := by
  have h (k : Fin 9) :
      eval a (if k = i ∨ k = j then 1 else polyLetter k) =
      skipPair (letter (a 0) (a 1) (a 2)) i j k := by
    simp only [skipPair, apply_ite (eval a), map_one, eval_letter]
  cases p <;> simp only [polyColumn, polyMinor, column, minor, map_mul, map_sub, h,
    eval_du, eval_dv, eval_dw]

def polyNum (x : Mat) (p : Plane) : Poly :=
  polyColumn p 0 1 * C (alt x 0 1) +
  polyColumn p 0 2 * C (alt x 0 2) +
  polyColumn p 0 3 * C (alt x 0 3) +
  polyColumn p 0 4 * C (alt x 0 4) +
  polyColumn p 0 5 * C (alt x 0 5) +
  polyColumn p 0 6 * C (alt x 0 6) +
  polyColumn p 0 7 * C (alt x 0 7) +
  polyColumn p 0 8 * C (alt x 0 8) +
  polyColumn p 1 2 * C (alt x 1 2) +
  polyColumn p 1 3 * C (alt x 1 3) +
  polyColumn p 1 4 * C (alt x 1 4) +
  polyColumn p 1 5 * C (alt x 1 5) +
  polyColumn p 1 6 * C (alt x 1 6) +
  polyColumn p 1 7 * C (alt x 1 7) +
  polyColumn p 1 8 * C (alt x 1 8) +
  polyColumn p 2 3 * C (alt x 2 3) +
  polyColumn p 2 4 * C (alt x 2 4) +
  polyColumn p 2 5 * C (alt x 2 5) +
  polyColumn p 2 6 * C (alt x 2 6) +
  polyColumn p 2 7 * C (alt x 2 7) +
  polyColumn p 2 8 * C (alt x 2 8) +
  polyColumn p 3 4 * C (alt x 3 4) +
  polyColumn p 3 5 * C (alt x 3 5) +
  polyColumn p 3 6 * C (alt x 3 6) +
  polyColumn p 3 7 * C (alt x 3 7) +
  polyColumn p 3 8 * C (alt x 3 8) +
  polyColumn p 4 5 * C (alt x 4 5) +
  polyColumn p 4 6 * C (alt x 4 6) +
  polyColumn p 4 7 * C (alt x 4 7) +
  polyColumn p 4 8 * C (alt x 4 8) +
  polyColumn p 5 6 * C (alt x 5 6) +
  polyColumn p 5 7 * C (alt x 5 7) +
  polyColumn p 5 8 * C (alt x 5 8) +
  polyColumn p 6 7 * C (alt x 6 7) +
  polyColumn p 6 8 * C (alt x 6 8) +
  polyColumn p 7 8 * C (alt x 7 8)

theorem eval_num (a : Fin 3 → ℚ) (p : Plane) (x : Mat) :
    eval a (polyNum x p) = numerator x p (a 0) (a 1) (a 2) := by
  simp only [polyNum, numerator, map_add, map_mul, eval_column, eval_C]

theorem polynomial_iff (x : Mat) : Wedge x ↔ ∀ p, polyNum x p = 0 := by
  constructor
  · exact fun h p => MvPolynomial.funext (fun a => by rw [eval_num, h, map_zero])
  · intro h p u v w
    have hh := eval_num ![u,v,w] p x
    rw [h p, map_zero] at hh
    exact hh.symm

/-- The polynomial denominator is not the zero polynomial. If the
numerator vanishes on its complement, its product with the denominator
vanishes everywhere. Cancellation in the polynomial ring finishes. -/
theorem regular_iff (x : Mat) :
    (∀ (p : Plane) (a : Fin 3 → ℚ), Regular a → numerator x p (a 0) (a 1) (a 2) = 0) ↔
      Wedge x := by
  refine ⟨fun h => (polynomial_iff x).mpr (fun p => ?_), fun h p a _ => h p (a 0) (a 1) (a 2)⟩
  have hz : denominator * polyNum x p = 0 := by
    apply MvPolynomial.funext
    intro a
    rw [map_mul, eval_num, map_zero]
    by_cases ha : Regular a
    · rw [h p a ha, mul_zero]
    · rw [not_ne_iff.mp (mt (denominator_ne_iff a).mp ha), zero_mul]
  exact (mul_eq_zero.mp hz).resolve_left den_ne

end
end A3.Alphabet
