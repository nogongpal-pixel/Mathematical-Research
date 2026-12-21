import LadderBox.Boundary

/-!
# Polynomial input for the section 3 active-support estimate

Every nonconstant monomial has a nonempty finite set of variables.
A disabled coordinate is replaced by zero before evaluating the product.
-/

namespace LadderBox

open Finset

/-- A squarefree polynomial with constant term one. Coefficients of terms
with identical supports can be combined. -/
structure GapPolynomial (ι : Type*) where
  terms : Finset (Finset ι)
  coeff : Finset ι → ℝ
  nonempty : ∀ D ∈ terms, D.Nonempty
  nonneg : ∀ D ∈ terms, 0 ≤ coeff D

variable {ι : Type*} [DecidableEq ι]

noncomputable def gapMonomial (y : ι → ℝ) (J D : Finset ι) : ℝ :=
  ∏ i ∈ D, if i ∈ J then y i else 0

noncomputable def GapPolynomial.eval (p : GapPolynomial ι) (y : ι → ℝ) (J : Finset ι) : ℝ :=
  1 + ∑ D ∈ p.terms, p.coeff D * gapMonomial y J D

variable {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)

include hy in
theorem gapMonomial_bounds (J D : Finset ι) :
    0 ≤ gapMonomial y J D ∧ gapMonomial y J D ≤ 1 :=
  have hn : ∀ i ∈ D, (0 : ℝ) ≤ if i ∈ J then y i else 0 :=
    fun i _ => by split <;> simp [(hy i).1]
  ⟨prod_nonneg hn, prod_le_one hn fun i _ => by split <;> simp [(hy i).2]⟩

include hy in
theorem gapMonomial_insert (J D : Finset ι) (j : ι) :
    gapMonomial y J D ≤ gapMonomial y (insert j J) D ∧
      gapMonomial y (insert j J) D ≤ gapMonomial y J D + y j :=
  if hj : j ∈ D then
    have h : gapMonomial y (insert j J) D ≤ y j :=
      calc
        _ = y j * gapMonomial y (insert j J) (D.erase j) := by
          simpa [gapMonomial] using
            (mul_prod_erase D (fun i => if i ∈ insert j J then y i else 0) hj).symm
        _ ≤ _ := mul_le_of_le_one_right (hy j).1
          (gapMonomial_bounds hy (insert j J) (D.erase j)).2
    ⟨if hJ : j ∈ J then by simp [insert_eq_of_mem hJ]
     else by
       simpa [show gapMonomial y J D = 0 from
         prod_eq_zero hj (by simp [hJ])] using (gapMonomial_bounds hy (insert j J) D).1,
     h.trans (le_add_of_nonneg_left (gapMonomial_bounds hy J D).1)⟩
  else
    have heq : gapMonomial y J D = gapMonomial y (insert j J) D :=
      prod_congr rfl fun i hi => by simp [show i ≠ j from fun e => hj (e ▸ hi)]
    ⟨heq.le, heq.ge.trans (le_add_of_nonneg_right (hy j).1)⟩

theorem GapPolynomial.eval_empty (p : GapPolynomial ι) (y : ι → ℝ) : p.eval y ∅ = 1 :=
  have hz : ∀ D ∈ p.terms, p.coeff D * gapMonomial y ∅ D = 0 :=
    fun D hD => (p.nonempty D hD).elim fun _ hi =>
      mul_eq_zero_of_right _ (prod_eq_zero hi (by simp))
  by rw [GapPolynomial.eval, sum_eq_zero hz, add_zero]

include hy in
theorem GapPolynomial.eval_bounds (p : GapPolynomial ι) {K : ℝ}
    (hK : ∑ D ∈ p.terms, p.coeff D ≤ K) (J : Finset ι) :
    1 ≤ p.eval y J ∧ p.eval y J ≤ 1 + K :=
  ⟨le_add_of_nonneg_right (sum_nonneg fun D hD =>
      mul_nonneg (p.nonneg D hD) (gapMonomial_bounds hy J D).1),
   add_le_add_left ((sum_le_sum fun D hD =>
      mul_le_of_le_one_right (p.nonneg D hD) (gapMonomial_bounds hy J D).2).trans hK) 1⟩

include hy in
theorem GapPolynomial.eval_insert (p : GapPolynomial ι) {K : ℝ}
    (hK : ∑ D ∈ p.terms, p.coeff D ≤ K) (J : Finset ι) (j : ι) :
    p.eval y J ≤ p.eval y (insert j J) ∧ p.eval y (insert j J) ≤ p.eval y J + K * y j :=
  ⟨add_le_add_left (sum_le_sum fun D hD =>
      mul_le_mul_of_nonneg_left (gapMonomial_insert hy J D j).1 (p.nonneg D hD)) 1,
   calc
    _ ≤ 1 + ∑ D ∈ p.terms, p.coeff D * (gapMonomial y J D + y j) :=
      add_le_add_left (sum_le_sum fun D hD =>
        mul_le_mul_of_nonneg_left (gapMonomial_insert hy J D j).2 (p.nonneg D hD)) 1
    _ = p.eval y J + (∑ D ∈ p.terms, p.coeff D) * y j := by
      simp only [mul_add, sum_add_distrib, GapPolynomial.eval, sum_mul, add_assoc]
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right hK (hy j).1) _⟩

include hy in
/-- The explicit section 3 bound now follows directly from the coefficient
budget on each polynomial, for every nonempty active support. -/
theorem gapDelta_polynomial_le {n : ℕ} (q : ℂ) {S : Finset ι} (hS : S.Nonempty)
    {K η : ℝ} (hK : 0 ≤ K) (hη : 0 < η) (hη' : η ≤ 1)
    (p : Fin n → GapPolynomial ι)
    (hcoeff : ∀ i, ∑ D ∈ (p i).terms, (p i).coeff D ≤ K) :
    ‖gapDelta (fun J => Complex.exp (-2 * q * ((∑ i, Real.log ((p i).eval y J) : ℝ) : ℂ))) S‖ ≤
      2 ^ (S.card - 1) * (2 * n / η * ‖q‖ * (1 + K) ^ (2 * n * ‖q‖ + η)) *
        ∏ j ∈ S, y j ^ (η / S.card) :=
  gapDelta_log_sum_le q hS hK hη hη' (fun j _ => (hy j).1)
    (P := fun i J => (p i).eval y J)
    (fun i J _ => (p i).eval_bounds hy (hcoeff i) J)
    (fun i j _ J _ => (p i).eval_insert hy (hcoeff i) J j)

end LadderBox
