import LadderBox.DoubleEvaluation
import LadderBox.SingleGamma
import LadderBox.BoundaryRows

/-! # The four leading ladder-box coefficients from the Schwinger integral

The index of `box` counts the interior edges of the chain. The loop count
is one greater. The regulator here is q = −ε.
-/
noncomputable section
namespace LadderBox
variable {x : ℝ}

namespace OrderedGaps

theorem all_row_evaluations (N : ℕ) (hx : 0 < x) :
    RowEvaluations N x (Obs.values x) where
  singles := fun _ _ hkp hpn a =>
    single_eq (v := Obs.values x) hkp hpn hx rfl rfl rfl rfl rfl rfl Obs.unit_score a
  integrable := fun _ _ hkp hpn i r hr => (double_evaluation hkp hpn hx i r hr).1
  pairs := fun _ _ hkp hpn i r hr => (double_evaluation hkp hpn hx i r hr).2

end OrderedGaps

namespace Ordered

/-- The total one- and two-gap contribution, including all rates and ties. -/
theorem boundary_identity (N : ℕ) (hN : 0 < N) (hx : 0 < x) :
    OrderedGaps.meanBoundary N x = boundaryClosed N x :=
  (OrderedGaps.meanBoundary_rows hx (OrderedGaps.all_row_evaluations N hx)).trans
    (Rates.rows_eval hN hx (Obs.scalar_relations hx))

/-- Equation (1), with a fourth-order remainder on the positive real axis.
The only input beyond the number of loops is positivity of the kinematic ratio. -/
theorem four_coefficients (n : ℕ) (hx : 0 < x) :
    cubicEstimate n x (fourthClosed (n+1) x) :=
  (fourth_iff_boundary n hx).mpr (boundary_identity _ (Nat.succ_pos n) hx)

theorem fourth_integral_eq (n : ℕ) (hx : 0 < x) :
    fourthIntegral (n+1) x = fourthClosed (n+1) x :=
  coefficient_unique (fourth_integral n hx) (four_coefficients n hx)

end Ordered
end LadderBox
end
