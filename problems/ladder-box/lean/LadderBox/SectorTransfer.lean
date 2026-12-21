import LadderBox.SectorLaw
import LadderBox.GapProduct
import LadderBox.GapInactive

/-!
# Integrating out inactive gaps in the positive-real sector law

These identities are valid on the whole positive interval where all
Gamma shapes are positive. Each active support includes exactly one
normalizing factor per gap in that support.
-/

open MeasureTheory Finset Filter
noncomputable section
namespace LadderBox.OrderedGaps

variable {n k p : ℕ} {x q : ℝ} {β : Option (Fin n) → ℝ} {rate : Gap n → ℝ}
variable (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x)
variable (hq : 0 < q) (hb : ∀ i, 0 < 1 + β i * q) (hr : ∀ j, 0 < rate j)

include hq hb hr in
theorem real_weight_integrable (A : Finset (Gap n)) :
    Integrable (activeWeight A β rate q) (sectorMeasure n) :=
  (shiftedGamma_real_integrable β q hb).mul_prod (gapProduct_integrable A rate hq hr)

include hkp hpn hx hq hb hr

theorem sector_integrable :
    Integrable (fun w => activeWeight univ β rate q w * laplaceCorner k p x q w univ)
      (sectorMeasure n) :=
  corner_integrable hkp hpn hx hq.le _ (real_weight_integrable hq hb hr univ)

/-- Make all constants explicit inside the Fubini integral.  The choice
of density support A need not match the mixed difference support S. -/
theorem normalized_delta_fubini (A S : Finset (Gap n)) :
    (∏ j ∈ A, (rate j : ℂ) * q) *
      (∫ w, activeWeight A β rate q w * gapDelta (laplaceCorner k p x q w) S
        ∂sectorMeasure n) =
      ∫ t, shiftedGamma β q t *
        (∫ y, gapDelta (laplaceCorner k p x q (t, y)) S * ∏ j ∈ A, ((rate j : ℂ) * q *
          Complex.exp (((rate j : ℂ) * q - 1) * (Real.log (y j) : ℂ)))
          ∂unitCube (Gap n)) ∂positiveOrthant (Option (Fin n)) :=
  have hi := delta_integrable hkp hpn hx hq.le S (real_weight_integrable hq hb hr A)
  calc
    _ = ∫ t, (∏ j ∈ A, (rate j : ℂ) * q) *
        (∫ y, activeWeight A β rate q (t, y) * gapDelta (laplaceCorner k p x q (t, y)) S
          ∂unitCube (Gap n)) ∂positiveOrthant (Option (Fin n)) :=
      (congrArg ((∏ j ∈ A, (rate j : ℂ) * q) * ·) (integral_prod _ hi)).trans
        (integral_const_mul _ _).symm
    _ = _ := integral_congr_ae (Eventually.of_forall fun t => by
      simp only [← integral_const_mul, activeWeight, prod_mul_distrib, mul_assoc, mul_comm,
        mul_left_comm])

/-- Only the normalizations for active gaps survive the inner integration. -/
theorem delta_full_eq_active (S : Finset (Gap n)) :
    (∏ j, (rate j : ℂ) * q) *
      (∫ w, activeWeight univ β rate q w * gapDelta (laplaceCorner k p x q w) S
        ∂sectorMeasure n) =
    (∏ j ∈ S, (rate j : ℂ) * q) *
      (∫ w, activeWeight S β rate q w * gapDelta (laplaceCorner k p x q w) S
        ∂sectorMeasure n) :=
  (normalized_delta_fubini hkp hpn hx hq hb hr univ S).trans
    (Eq.trans (integral_congr_ae ((ae_positiveOrthant _).mono fun t ht =>
      congrArg (shiftedGamma β q t * ·) (integral_active_gap S
        (fun y => gapDelta (laplaceCorner k p x q (t, y)) S)
        (fun y z hy => by
          simpa only [laplaceCorner_eq hkp hpn hx ht] using
            (Sector.ofGamma hkp hpn hx ht).gapDelta_congr S q y z hy)
        rate hq (fun j _ => hr j))))
    (normalized_delta_fubini hkp hpn hx hq hb hr S S).symm)

/-- Exact finite sum, including the empty support. -/
theorem sectorIntegral_eq_sum :
    sectorIntegral k p x β rate (q : ℂ) =
      ∑ S ∈ univ.powerset, correction k p x β rate S q :=
  calc
    _ = ∑ S ∈ univ.powerset, (∏ j, (rate j : ℂ) * q) *
        ∫ w, activeWeight univ β rate q w * gapDelta (laplaceCorner k p x q w) S
          ∂sectorMeasure n := by
      rw [sectorIntegral, integral_eq_sum_delta hkp hpn hx hq.le
        (real_weight_integrable hq hb hr univ), mul_sum]
    _ = _ := sum_congr rfl fun S _ =>
      (delta_full_eq_active hkp hpn hx hq hb hr S).trans (by
        rw [prod_mul_distrib, prod_const, mul_assoc]
        rfl)

end LadderBox.OrderedGaps
end
