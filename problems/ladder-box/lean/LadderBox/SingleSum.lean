import LadderBox.FaceDerivative
import LadderBox.SingletonSum
import LadderBox.Scalar

/-! # From the single-gap integrals to the ordered second-order coefficient -/

namespace LadderBox.OrderedGaps
open MeasureTheory

/-- Combined scalar integral contribution at fixed ordered counts. -/
noncomputable def singleAnswer (n k p : ℕ) (x : ℝ) : ℝ :=
  singletonTotal n k p (Scalar.I x) (Scalar.I x⁻¹)
    (LadderBox.Sector.zetaNat 2 / 2) (LadderBox.Sector.zetaNat 2)

/-- Given the single-gap integral evaluations, collect all first derivatives
of weighted faces with one active gap. -/
theorem sum_weighted_singleton {n k p : ℕ} {x : ℝ}
    (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x)
    (h : ∀ a : Gap n,
      (∫ w, singletonLog k p x a w ∂ladderMeasure (Option (Fin n)) (Gap n)) =
        kindValue (singletonKind k p a) (Scalar.I x) (Scalar.I x⁻¹)
          (LadderBox.Sector.zetaNat 2 / 2) (LadderBox.Sector.zetaNat 2)) :
    (∑ a : Gap n, deriv (weightedFace n k p x {a}) 0) =
      -2 * (singleAnswer n k p x : ℂ) := by
  simp only [weighted_singleton hkp hpn hx, h]
  rw [← Finset.mul_sum, ← Complex.ofReal_sum, singleton_rate_sum hkp hpn]
  rfl

end LadderBox.OrderedGaps
