import LadderBox.Quadratic
import LadderBox.SingleSum
import LadderBox.OneGap
import LadderBox.LogIntegralPlus
import LadderBox.SingletonRatio

/-! # Evaluation of the single-gap boundary coefficient at second order -/
noncomputable section
namespace LadderBox.OrderedGaps
open MeasureTheory Finset
variable {n k p : ℕ} {x : ℝ}

theorem singletonLog_value (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x) (a : Gap n) :
    (∫ w, singletonLog k p x a w ∂ladderMeasure (Option (Fin n)) (Gap n)) =
    kindValue (singletonKind k p a) (Scalar.I x) (Scalar.I x⁻¹)
      (LadderBox.Sector.zetaNat 2/2) (LadderBox.Sector.zetaNat 2) := by
  have e : (∫ w, singletonLog k p x a w ∂ladderMeasure (Option (Fin n)) (Gap n)) =
      ∫ w, (∏ i, Real.exp (-w.1 i)) *
        ((w.2 a)⁻¹ * Real.log (1 + w.2 a * singletonCoeff k p x w.1 a))
        ∂ladderMeasure (Option (Fin n)) (Gap n) := by
    refine integral_congr_ae ((ae_ladderMeasure _ _).mono fun w hw => ?_)
    simp only [singletonLog, sum_log_faceRatio_singleton hkp hpn hx hw.1 w.2 a]
  rw [e]
  cases ha : singletonKind k p a <;> simp only [singletonCoeff, ha, kindValue]
  · exact Ratio.oneGap_ratio a (Option.some_ne_none a.2) hx
  · simpa only [div_mul_eq_div_div, inv_mul_eq_div] using
      Ratio.oneGap_ratio a (Ne.symm (Option.some_ne_none a.2)) (inv_pos.mpr hx)
  · simpa only [mul_one] using
      (Ratio.oneGap_unit (Option (Fin n)) a).trans Scalar.integral_log_plus
  · simpa only [one_mul] using
      (Ratio.oneGap_ratio a (show some (previousSite a.2) ≠ some a.2 from fun h =>
        previousSite_ne_of_W ha (Option.some.inj h)) zero_lt_one).trans Scalar.I_one_zeta
  · simp

theorem sector_second (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x) :
    (∑ a : Gap n, deriv (weightedFace n k p x {a}) 0) = -2 * (singleAnswer n k p x : ℂ) :=
  sum_weighted_singleton hkp hpn hx (singletonLog_value hkp hpn hx)

end LadderBox.OrderedGaps
end
