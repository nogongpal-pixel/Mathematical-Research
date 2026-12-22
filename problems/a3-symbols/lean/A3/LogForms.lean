import A3.Polynomial
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp

namespace A3.Alphabet

private theorem skip_prod (L : Fin 9 → Jet) (i j : Fin 9) (h : i ≠ j) :
    (∏ k, (L k).val) = (L i).val * (L j).val * ∏ k, skipPair L i j k := by
  have eq (k : Fin 9) : (L k).val = ((if k = i then (L k).val else 1) *
      (if k = j then (L k).val else 1)) * skipPair L i j k := by
    by_cases hi : k = i <;> by_cases hj : k = j <;> simp [skipPair, hi, hj, h, Ne.symm h] at *
  have prod := Finset.prod_congr (Eq.refl (Finset.univ : Finset (Fin 9))) (fun k _ => eq k)
  simpa only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true] using prod

private theorem column_eq (u v w : ℚ) (p : Plane) (i j : Fin 9) :
    column p u v w i j =
    minor p (letter u v w i) (letter u v w j) * ∏ k, skipPair (letter u v w) i j k := by
  simp [column, Fin.prod_univ_succ, mul_assoc]

set_option maxHeartbeats 2000000 in
private theorem numerator_eq (u v w : ℚ) (p : Plane) (x : Mat) :
    numerator x p u v w =
      ∑ i : Fin 9, ∑ j : Fin 9, if i < j then column p u v w i j * alt x i j else 0 := by
  simp (config := {decide := true}) [numerator, Fin.sum_univ_succ, add_assoc]

noncomputable section
open MvPolynomial

/-- The coordinate of d log(letter i) along variable r at the point a. -/
def dlog (a : Fin 3 → ℚ) (i : Fin 9) (r : Fin 3) : ℚ :=
  eval a (pderiv r (polyLetter i)) / eval a (polyLetter i)

def Plane.left : Plane → Fin 3
  | .uv | .uw => 0
  | .vw => 1

def Plane.right : Plane → Fin 3
  | .uv => 1
  | .uw | .vw => 2

def logMinor (a : Fin 3 → ℚ) (p : Plane) (i j : Fin 9) : ℚ :=
  dlog a i p.left * dlog a j p.right - dlog a i p.right * dlog a j p.left

/-- Vanishing at every regular point of each component of the logarithmic
    two-form. Antisymmetrization combines the two orders of each pair. -/
def LogWedge (x : Mat) : Prop :=
  ∀ (p : Plane) (a : Fin 3 → ℚ), Regular a →
    (∑ i : Fin 9, ∑ j : Fin 9, if i < j then logMinor a p i j * alt x i j else 0) = 0

private theorem eval_ne (a : Fin 3 → ℚ) (ha : Regular a) (i : Fin 9) :
    (letter (a 0) (a 1) (a 2) i).val ≠ 0 :=
  (eval_letter a i) ▸ (ha i)

private theorem minor_clear (a : Fin 3 → ℚ) (ha : Regular a) (p : Plane) (i j : Fin 9) :
    (letter (a 0) (a 1) (a 2) i).val * (letter (a 0) (a 1) (a 2) j).val *
      logMinor a p i j = minor p (letter (a 0) (a 1) (a 2) i) (letter (a 0) (a 1) (a 2) j) := by
  cases p <;> simp only [logMinor, Plane.left, Plane.right, dlog, eval_du, eval_dv,
    eval_dw, eval_letter, minor] <;> field_simp [eval_ne a ha]

private theorem logColumn (a : Fin 3 → ℚ) (ha : Regular a) (p : Plane) (i j : Fin 9) (h : i ≠ j) :
    (∏ k, (letter (a 0) (a 1) (a 2) k).val) * logMinor a p i j =
      column p (a 0) (a 1) (a 2) i j := by
  rw [column_eq, skip_prod _ i j h, mul_right_comm, minor_clear a ha]

private theorem sum_clear (a : Fin 3 → ℚ) (ha : Regular a) (p : Plane) (x : Mat) :
    (∏ k, (letter (a 0) (a 1) (a 2) k).val) *
      (∑ i : Fin 9, ∑ j : Fin 9, if i < j then logMinor a p i j * alt x i j else 0) =
      numerator x p (a 0) (a 1) (a 2) := by
  rw [numerator_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ =>
    (Finset.mul_sum ..).trans (Finset.sum_congr rfl (fun j _ => ?_)))
  by_cases h : i < j
  · rw [if_pos h, if_pos h, ← mul_assoc, logColumn a ha p i j h.ne]
  · rw [if_neg h, if_neg h, mul_zero]

/-- Clearing the denominator introduces no additional constraints. -/
theorem logWedge_iff (x : Mat) : LogWedge x ↔ Wedge x := by
  refine Iff.trans ?_ (regular_iff x)
  refine forall_congr' (fun p => forall_congr' (fun a => imp_congr_right (fun ha => ?_)))
  rw [← sum_clear a ha p x, mul_eq_zero_iff_left (Finset.prod_ne_zero_iff.mpr (fun k _ => eval_ne a ha k))]

end
end A3.Alphabet
