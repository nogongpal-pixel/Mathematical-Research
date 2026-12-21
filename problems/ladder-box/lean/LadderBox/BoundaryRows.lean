import LadderBox.SingleTotals
import LadderBox.RowAggregation

/-! # From actual site integrals to the fourth coefficient

Main.lean discharges the integral identifications in RowEvaluations
and the scalar identities in ScalarRelations using the same set of values. -/
noncomputable section
namespace LadderBox.OrderedGaps
open Finset Rates
variable {n k p : ℕ} {x : ℝ} {v : Values}

theorem sectorBoundary_rows (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x)
    (h : RowEvaluations n x v) :
    sectorBoundary n k p x = (∑ a : Gap n, singleEntry n k p x v a) +
      siteRows n k p (pairEntry x v) := by
  rw [sector_rows hkp hpn hx (h.integrable k p hkp hpn), siteRows]
  refine congrArg₂ (· + ·) (sum_congr rfl (fun a _ => h.singles k p hkp hpn a)) ?_
  refine sum_congr rfl fun i _ => sum_congr rfl fun r _ => ?_
  by_cases hs : rowSite r k p i
  · rw [if_pos hs, if_pos hs, h.pairs k p hkp hpn i r hs]
  · rw [if_neg hs, if_neg hs]

theorem meanBoundary_rows (hx : 0 < x) (h : RowEvaluations n x v) :
    meanBoundary n x = xy n x v + wz n x v + cross n v := by
  rw [← average_all_rows, meanBoundary]
  unfold LadderBox.Sector.average
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  have hm := max_le (Nat.le_of_lt_succ (mem_range.mp ha)) (Nat.le_of_lt_succ (mem_range.mp hb))
  simp only [sectorBoundary_rows min_le_max hm hx h]

theorem fourth_of_row_evaluations (hx : 0 < x) (hs : ScalarRelations x v)
    (h : RowEvaluations (n+1) x v) :
    Ordered.cubicEstimate n x (Ordered.fourthClosed (n+1) x) :=
  fourth_of_rows hx hs (meanBoundary_rows hx h)

end LadderBox.OrderedGaps
end
