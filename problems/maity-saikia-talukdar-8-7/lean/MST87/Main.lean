import MST87.Product
import MST87.Stabilize

/-!
Maity–Saikia–Talukdar, Conjecture 8.7 (arXiv:2612.30124v1, p. 22).

This file records the earlier conditional reduction via Radu's criterion.
The unconditional proof is MST87.conjecture_8_7 in MST87/Theorem.lean.
The function t uses equation (1.2).
-/
namespace MST87
noncomputable section
open PowerSeries

/-- The generating product f₃/(f₁ f₂) from (1.2). -/
def t (n : ℕ) : ℤ := coeff n (T n)

theorem t_stabilizes {n N : ℕ} (h : n ≤ N) : coeff n (T N) = t n :=
  T_stable n N h

/-- Lemma 3.1, equation (3.1) of the source paper. -/
def Dissection : Prop := ∀ n, t (4*n+1) = coeff n (J n)

theorem corrected_coefficients (eq31 : Dissection) (n : ℕ) :
    etaCoeff exponents n ≡ t (4*n+1) [ZMOD 512] :=
  (eq31 n).symm ▸ eta_compare n

/-- With the two cited results, the infinite assertion is equivalent to
a finite test on the coefficients of the original product (1.2). -/
theorem reduction_8_7 (eq31 : Dissection) (radu : FiniteCriterion etaCoeff) :
    AllIndices t ↔ Initial t :=
  finite_reduction radu (corrected_coefficients eq31)

/-- The three external inputs are arguments, never axioms. -/
theorem conjecture_8_7_of_inputs (eq31 : Dissection)
    (radu : FiniteCriterion etaCoeff) (computed : Initial t)
    (B n : ℕ) (hB : B = 1365 ∨ B = 2373 ∨ B = 2877) :
    t (3528*n+B) ≡ 0 [ZMOD 512] :=
  (reduction_8_7 eq31 radu).mpr computed B hB n

end
end MST87
