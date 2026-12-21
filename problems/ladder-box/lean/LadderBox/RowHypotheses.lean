import LadderBox.RowValue
import LadderBox.RowTotals
import LadderBox.RowReduction

/-! # Boundary integrals corresponding to the scalar entries of the tables -/
noncomputable section
namespace LadderBox.OrderedGaps
open Finset Rates Real MeasureTheory

/-- The cubic singleton coefficient, including the outer gap rate. -/
def singleEntry (n k p : ℕ) (x : ℝ) (v : Values) (a : Gap n) : ℝ :=
  let L := (2*(k:ℝ)-n)*log x
  let j := singletonKind k p a
  let c := gapRate n k p a
  c * (kindValue j
    (L*Scalar.I x + v.A - 2*k*v.B - v.K)
    (L*Scalar.I x⁻¹ - 2*k*v.A' - v.B' - v.K')
    (L*LadderBox.Sector.zetaNat 2/2 - LadderBox.Sector.zetaNat 3/4)
    (L*LadderBox.Sector.zetaNat 2 - LadderBox.Sector.zetaNat 3)
    - c * kindValue j (Scalar.T x) (Scalar.T x⁻¹)
      (3*LadderBox.Sector.zetaNat 3/4) (2*LadderBox.Sector.zetaNat 3))

/-- The scalar integral in each double row before multiplication by the rates. -/
def pairEntry (x : ℝ) (v : Values) : PairRow → ℝ :=
  pairRowValue (Scalar.T x) v.Jxx (Scalar.T x) v.v₃ v.Jz1 v.v₅ v.J1z
    (LadderBox.Sector.zetaNat 3) (3*LadderBox.Sector.zetaNat 3/4)
    v.v₉ v.v₁₀ v.v₁₁ (2*LadderBox.Sector.zetaNat 3)

/-- Integral evaluations needed for a given loop count. The site condition
prevents evaluating indices outside the ordered sector. -/
structure RowEvaluations (n : ℕ) (x : ℝ) (v : Values) : Prop where
  singles : ∀ k p, k ≤ p → p ≤ n → ∀ a : Gap n,
    singleContribution n k p x a = singleEntry n k p x v a
  integrable : ∀ k p, k ≤ p → p ≤ n → ∀ (i : Fin n) (r : PairRow),
    rowSite r k p i → Integrable (rowKernel r x i) (ladderMeasure (Option (Fin n)) (Gap n))
  pairs : ∀ k p, k ≤ p → p ≤ n → ∀ (i : Fin n) (r : PairRow),
    rowSite r k p i → rowValue r x i = pairEntry x v r

end LadderBox.OrderedGaps
end
