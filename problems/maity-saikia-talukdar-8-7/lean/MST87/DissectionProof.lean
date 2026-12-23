import MST87.Second
import MST87.Extract
namespace MST87
open PowerSeries
noncomputable section

/-- A formal proof of Maity–Saikia–Talukdar (3.1) from the generating product.
The two bisections are proved in the power series ring over ℤ. -/
theorem dissection : Dissection :=
  extract (firstDissect firstKey firstCore psi_prod phi_prod) secondDissect

theorem coeff_four (n : ℕ) : t (4*n+1) = coeff n (J n) := dissection n

theorem corrected_four (n : ℕ) :
    etaCoeff exponents n ≡ t (4*n+1) [ZMOD 512] :=
  corrected_coefficients dissection n

/-- Remaining analytic obligation and finite check are stated explicitly. -/
theorem reduction_with_criterion (radu : FiniteCriterion etaCoeff) :
    AllIndices t ↔ Initial t := reduction_8_7 dissection radu

theorem conjecture_8_7_of_criterion_and_check
    (radu : FiniteCriterion etaCoeff) (computed : Initial t)
    (B n : ℕ) (hB : B = 1365 ∨ B = 2373 ∨ B = 2877) :
    t (3528*n+B) ≡ 0 [ZMOD 512] :=
  (reduction_with_criterion radu).mpr computed B hB n

end
end MST87
