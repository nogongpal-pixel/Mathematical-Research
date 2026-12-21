import LadderBox.PairPolynomials

/-! # Integrand and integral of one two-gap table row -/

noncomputable section
namespace LadderBox.OrderedGaps
open Finset MeasureTheory
variable {n : ℕ}

def rowKernel (r : PairRow) (x : ℝ) (i : Fin n) (w : Domain n) : ℝ :=
  (∏ j, Real.exp (-w.1 j)) * (w.2 (rowLeft r i) * w.2 (rowRight r i))⁻¹ *
    rowLog r x w.1 w.2 i

def rowValue (r : PairRow) (x : ℝ) (i : Fin n) : ℝ :=
  ∫ w, rowKernel r x i w ∂ladderMeasure (Option (Fin n)) (Gap n)

end LadderBox.OrderedGaps
end
