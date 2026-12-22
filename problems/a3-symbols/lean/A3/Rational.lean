import A3.LogForms
import Mathlib.RingTheory.Localization.FractionRing

/-! Formulation over the rational function field ℚ(u,v,w).
Each ordered pair of slots contributes once to the exterior two-form. -/
namespace A3.Alphabet

noncomputable section
open MvPolynomial

abbrev K := FractionRing Poly

/-- Partial logarithmic derivative in the rational function field. -/
def rationalDlog (i : Fin 9) (r : Fin 3) : K :=
  algebraMap Poly K (pderiv r (polyLetter i)) / algebraMap Poly K (polyLetter i)

def rationalMinor (p : Plane) (i j : Fin 9) : K :=
  rationalDlog i p.left * rationalDlog j p.right -
  rationalDlog i p.right * rationalDlog j p.left

/-- All three components of the wedge vanish as rational functions. -/
def RationalWedge (x : Mat) : Prop :=
  ∀ p, (∑ i : Fin 9, ∑ j : Fin 9,
    rationalMinor p i j * algebraMap Poly K (C (x i j))) = 0

private theorem letter_ne (i : Fin 9) : algebraMap Poly K (polyLetter i) ≠ 0 := by
  have h : eval (fun _ => 2) (polyLetter i) ≠ 0 := by
    fin_cases i <;> norm_num [polyLetter]
  exact fun he => h (by rw [IsFractionRing.to_map_eq_zero_iff.mp he, map_zero])

private theorem den_ne : algebraMap Poly K denominator ≠ 0 := by
  rw [denominator, map_prod]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => letter_ne i)

private theorem cancel_pair {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (c d e f : K) :
    a * b * (c / a * (d / b) - e / a * (f / b)) = c*d - e*f := by
  field_simp

private theorem minor_clear (p : Plane) (i j : Fin 9) :
    algebraMap Poly K (polyLetter i) * algebraMap Poly K (polyLetter j) *
      rationalMinor p i j = algebraMap Poly K (polyMinor p i j) := by
  cases p <;> simp only [rationalMinor, Plane.left, Plane.right, rationalDlog,
    polyMinor, map_mul, map_sub] <;> apply cancel_pair (letter_ne i) (letter_ne j)

private def skipped (i j k : Fin 9) : Poly :=
  if k = i ∨ k = j then 1 else polyLetter k

private theorem den_split (i j : Fin 9) (h : i ≠ j) :
    denominator = polyLetter i * polyLetter j * ∏ k : Fin 9, skipped i j k := by
  have eq (k : Fin 9) : polyLetter k = ((if k = i then polyLetter k else 1) *
      (if k = j then polyLetter k else 1)) * skipped i j k := by
    by_cases hi : k = i <;> by_cases hj : k = j <;>
      simp [skipped, hi, hj, h, Ne.symm h] at *
  have prod := Finset.prod_congr (Eq.refl (Finset.univ : Finset (Fin 9))) (fun k _ => eq k)
  simpa only [denominator, Finset.prod_mul_distrib, Finset.prod_ite_eq',
    Finset.mem_univ, if_true] using prod

private theorem column_clear (p : Plane) (i j : Fin 9) (h : i ≠ j) :
    algebraMap Poly K denominator * rationalMinor p i j =
      algebraMap Poly K (polyColumn p i j) := by
  have hc : polyColumn p i j = polyMinor p i j * ∏ k, skipped i j k := by
    simp [polyColumn, skipped, Fin.prod_univ_succ, mul_assoc]
  rw [den_split i j h, hc, map_mul, map_mul, mul_right_comm, minor_clear, map_mul]

set_option maxHeartbeats 2000000 in
private theorem polyNum_eq (x : Mat) (p : Plane) :
    polyNum x p = ∑ i : Fin 9, ∑ j : Fin 9,
      if i < j then polyColumn p i j * C (alt x i j) else 0 := by
  simp (config := {decide := true}) [polyNum, Fin.sum_univ_succ, add_assoc]

private theorem upper_sum (f : Fin 9 → Fin 9 → K) (hf : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) =
      ∑ i, ∑ j, if i < j then f i j + f j i else 0 := by
  let g := fun i j => if i < j then f i j else 0
  let h := fun i j => if i < j then f j i else 0
  have left (i j) : f i j = g i j + h j i := by
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [g, h, hij, not_lt.mpr hij.le]
    · simp [g, h, hij, hf]
    · simp [g, h, hij, not_lt.mpr hij.le]
  have right (i j) : (if i < j then f i j + f j i else 0) = g i j + h i j := by
    by_cases hij : i < j <;> simp [g, h, hij]
  have split : (∑ i, ∑ j, f i j) = ∑ i, ∑ j, (g i j + h j i) :=
    Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => left i j))
  rw [split]
  simp only [right, Finset.sum_add_distrib]
  exact congrArg (_ + ·) Finset.sum_comm

private theorem minor_flip (p : Plane) (i j : Fin 9) :
    rationalMinor p j i = -rationalMinor p i j := by
  simp only [rationalMinor, neg_sub]
  exact congrArg₂ (· - ·) (mul_comm _ _) (mul_comm _ _)

private theorem clear_sum (x : Mat) (p : Plane) :
    algebraMap Poly K denominator *
      (∑ i : Fin 9, ∑ j : Fin 9, rationalMinor p i j * algebraMap Poly K (C (x i j))) =
      algebraMap Poly K (polyNum x p) := by
  have hd (i : Fin 9) : rationalMinor p i i * algebraMap Poly K (C (x i i)) = 0 := by
    simp only [rationalMinor, sub_eq_zero.mpr (mul_comm _ _), zero_mul]
  rw [upper_sum _ hd, polyNum_eq, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hij : i < j
  · rw [if_pos hij, if_pos hij, minor_flip p i j, neg_mul, ← sub_eq_add_neg, ← mul_sub,
      ← mul_assoc, column_clear p i j hij.ne, map_mul, alt, map_sub, map_sub]
  · rw [if_neg hij, if_neg hij, mul_zero, map_zero]

/-- Equality in ℚ(u,v,w) is exactly equivalent to the polynomial test. -/
theorem rational_iff (x : Mat) : RationalWedge x ↔ Wedge x := by
  refine Iff.trans ?_ (polynomial_iff x).symm
  refine forall_congr' (fun p => ?_)
  rw [← IsFractionRing.to_map_eq_zero_iff (R := Poly) (K := K), ← clear_sum, mul_eq_zero_iff_left den_ne]

end
end A3.Alphabet
