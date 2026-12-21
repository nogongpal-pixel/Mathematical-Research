import LadderBox.SectorIntegral
import LadderBox.Bulk

/-!
# The positive-real sector integral and its finite expansion

All powers in the gap variables are integrable on the real slice.
The exponential at each corner has norm at most one almost everywhere.
This permits distributing the mixed-difference sum under the full measure.
-/

open MeasureTheory Filter Finset
noncomputable section
namespace LadderBox.OrderedGaps

variable {n k p : ℕ} {x q : ℝ}

abbrev sectorMeasure (n : ℕ) : Measure (Domain n) :=
  ladderMeasure (Option (Fin n)) (Gap n)

/-- The exponential at corner J, with all inactive coordinates set to zero. -/
def laplaceCorner (k p : ℕ) (x : ℝ) (z : ℂ) (w : Domain n) (J : Finset (Gap n)) :=
  Complex.exp (-2 * z * ((∑ i, Real.log (faceRatio k p x w i J) : ℝ) : ℂ))

/-- The product of densities, with their constants placed outside the integral. -/
def sectorIntegral (k p : ℕ) (x : ℝ) (β : Option (Fin n) → ℝ) (rate : Gap n → ℝ)
    (z : ℂ) : ℂ :=
  (∏ j, (rate j : ℂ) * z) *
    ∫ w, activeWeight univ β rate z w * laplaceCorner k p x z w univ ∂sectorMeasure n

theorem laplaceCorner_measurable (k p : ℕ) (x : ℝ) (z : ℂ) (J : Finset (Gap n)) :
    Measurable (fun w => laplaceCorner k p x z w J) :=
  (measurable_const.mul
    (Finset.measurable_sum univ fun i _ => (faceRatio_measurable k p x i J).log).complex_ofReal).cexp

variable (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x)
include hkp hpn hx

theorem laplaceCorner_eq {t : Option (Fin n) → ℝ} (ht : ∀ i, 0 < t i)
    (y : Gap n → ℝ) (z : ℂ) :
    laplaceCorner k p x z (t, y) = (Sector.ofGamma hkp hpn hx ht).face y z :=
  funext fun J => congrArg (fun v : ℝ => Complex.exp (-2 * z * (v : ℂ)))
    (sum_congr rfl (fun i _ => congrArg Real.log (faceRatio_eq hkp hpn hx
      (w := (t, y)) ht i J)))

theorem laplaceCorner_norm_le (hq : 0 ≤ q) (J : Finset (Gap n)) :
    ∀ᵐ w ∂sectorMeasure n, ‖laplaceCorner k p x (q : ℂ) w J‖ ≤ 1 :=
  (ae_ladderMeasure (Option (Fin n)) (Gap n)).mono fun w hw =>
    let r := Sector.ofGamma hkp hpn hx hw.1
    have hy : ∀ j, 0 ≤ w.2 j ∧ w.2 j ≤ 1 :=
      fun j => ⟨(hw.2 j).1.le, (hw.2 j).2.le⟩
    have hr : 0 ≤ ∑ i, Real.log ((r.poly i).eval w.2 J) :=
      sum_nonneg fun i _ => Real.log_nonneg ((r.poly i).eval_bounds hy (r.coeff_le_budget i) J).1
    have hz : ∀ a : ℝ, 0 ≤ a → ‖Complex.exp (-2 * (q : ℂ) * (a : ℂ))‖ ≤ 1 :=
      fun a ha => by
        simpa only [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, Complex.neg_re, Complex.re_ofNat]
          using (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr zero_le_two) hq) ha))
    calc
      _ = ‖r.face w.2 (q : ℂ) J‖ := congrArg norm
        (congrFun (laplaceCorner_eq hkp hpn hx hw.1 w.2 q) J)
      _ ≤ 1 := hz _ hr

/-- Any integrable density may be multiplied by an individual real-slice corner. -/
theorem corner_integrable (hq : 0 ≤ q) (J : Finset (Gap n))
    {W : Domain n → ℂ} (hW : Integrable W (sectorMeasure n)) :
    Integrable (fun w => W w * laplaceCorner k p x (q : ℂ) w J) (sectorMeasure n) := by
  simpa only [mul_comm] using
    hW.bdd_mul' (laplaceCorner_measurable k p x q J).aestronglyMeasurable
      (laplaceCorner_norm_le hkp hpn hx hq J)

/-- Integrability holds for every support individually before summation. -/
theorem delta_integrable (hq : 0 ≤ q) (S : Finset (Gap n))
    {W : Domain n → ℂ} (hW : Integrable W (sectorMeasure n)) :
    Integrable (fun w => W w * gapDelta (laplaceCorner k p x q w) S) (sectorMeasure n) :=
  have hi := integrable_finset_sum S.powerset
    (f := fun J w => (-1 : ℂ) ^ (S.card - J.card) * (W w * laplaceCorner k p x q w J))
    (fun J _ => (corner_integrable hkp hpn hx hq J hW).const_mul _)
  by simpa only [gapDelta, mul_sum, mul_left_comm] using hi

/-- Exact finite expansion with the full density still present in every term. -/
theorem integral_eq_sum_delta (hq : 0 ≤ q) {W : Domain n → ℂ}
    (hW : Integrable W (sectorMeasure n)) :
    (∫ w, W w * laplaceCorner k p x q w univ ∂sectorMeasure n) =
      ∑ S ∈ univ.powerset, ∫ w, W w * gapDelta (laplaceCorner k p x q w) S ∂sectorMeasure n :=
  calc
    _ = ∫ w, ∑ S ∈ univ.powerset, W w * gapDelta (laplaceCorner k p x q w) S
        ∂sectorMeasure n := integral_congr_ae (Eventually.of_forall fun w => by
      simp only [← mul_sum, sum_gapDelta])
    _ = _ := integral_finset_sum _
      (f := fun S w => W w * gapDelta (laplaceCorner k p x q w) S)
      (fun S _ => delta_integrable hkp hpn hx hq S hW)

end LadderBox.OrderedGaps
end
