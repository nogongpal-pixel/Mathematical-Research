import K3.Core

/-! Uniform quadratic mass bound in the boundary sup metric. -/

open Posture Posture.SimplexBoundary MeasureTheory Set Metric
open scoped ENNReal NNReal
noncomputable section

namespace K3

local instance ballCardFact : Fact (3 ≤ Fintype.card (Fin 4)) := ⟨by decide⟩

private theorem centered_coord (x : Boundary) (r : ℝ) (y : Ambient) (i : Fin 4) :
    AffineMap.homothety (x : Ambient) r y i = r * y i + (1 - r) * x i := by
  rw [AffineMap.homothety_apply]
  simp only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

private theorem contracted_facet_subset (x : Boundary) {i : Fin 4} (hi : x i = 0)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    AffineMap.homothety (x : Ambient) r '' facetSet i ⊆
      (fun y : Boundary => (y : Ambient)) '' closedBall x r := by
  rintro _ ⟨y, hy, rfl⟩
  have hb : AffineMap.homothety (x : Ambient) r y ∈ simplexBoundary (Fin 4) := by
    refine ⟨⟨fun j => ?_, ?_⟩, i, ?_⟩
    · rw [centered_coord]
      exact add_nonneg (mul_nonneg hr.le (hy.1.1 j)) (mul_nonneg (sub_nonneg.mpr hr1) (x.nonneg j))
    · simp [centered_coord, Finset.sum_add_distrib, ← Finset.mul_sum, hy.1.2, x.sum_eq_one]
    · simp [centered_coord, hy.2, hi]
  refine ⟨SimplexBoundary.mk _ hb, mem_closedBall.mpr ?_, rfl⟩
  rw [← isometry_coe.dist_eq, dist_pi_le_iff hr.le]
  intro j
  rw [coe_mk, centered_coord, Real.dist_eq,
    show r * y j + (1-r) * x j - x j = r * (y j - x j) by ring,
    abs_mul, abs_of_pos hr]
  have hj := simplex_subset_pi_Icc hy.1 j (mem_univ _)
  exact mul_le_of_le_one_right hr.le (abs_le.mpr
    ⟨by linarith only [hj.1, x.le_one j], by linarith only [hj.2, x.nonneg j]⟩)

/-- Every point lies in some facet of mass `1/4`. Its contraction by `r` about
the point fits in the closed ball and retains a fraction `r²` of that mass. -/
theorem closedBall_mass (x : Boundary) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    r^2/4 ≤ μ.real (closedBall x r) := by
  obtain ⟨i, hi⟩ := x.exists_eq_zero
  have hd := facetDim_pos (ι := Fin 4)
  have hH := measure_mono (μ := μH[(Fintype.card (Fin 4) : ℝ) - 2])
    (contracted_facet_subset x hi hr hr1)
  rw [hausdorffMeasure_image_coe hd.le, hausdorffMeasure_homothety_image hd.le _ hr.ne',
    ← image_coe_facet, hausdorffMeasure_image_coe hd.le, ENNReal.smul_def, smul_eq_mul] at hH
  have hμ : ((‖r‖₊ ^ ((Fintype.card (Fin 4) : ℝ) - 2) : ℝ≥0) : ℝ≥0∞) *
      μ (facet i) ≤ μ (closedBall x r) := by
    simp only [μ, uniformMeasure, Measure.smul_apply, smul_eq_mul]
    rw [mul_left_comm]
    exact mul_le_mul_right hH _
  refine le_trans (le_of_eq ?_) (ENNReal.toReal_mono (measure_ne_top μ _) hμ)
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_rpow, coe_nnnorm,
    Real.norm_of_nonneg hr.le, uniformMeasure_facet, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  norm_num [div_eq_mul_inv, Real.rpow_two]

/-- A peak of height `ε` forces a lower bound on the integral. -/
theorem integral_of_peak {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (s : Boundary → ℝ) (hs : Continuous s) (hn : ∀ x, 0 ≤ s x)
    (hl : ∀ x y, |s x - s y| ≤ 8 * dist x y) (x : Boundary) (hx : ε ≤ s x) :
    ε^3 / 2048 ≤ ∫ y, s y ∂μ := by
  have hm := closedBall_mass x (show 0 < ε / 16 by positivity) (by linarith only [hε1])
  have hi : Integrable s μ := hs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace s)
  rw [show ε^3 / 2048 = ((ε/16)^2 / 4) * (ε/2) by ring]
  refine (mul_le_mul_of_nonneg_right hm (half_pos hε).le).trans
    (le_trans ?_ (setIntegral_le_integral (s := closedBall x (ε/16)) hi
      (Filter.Eventually.of_forall hn)))
  rw [← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_mono_on (integrable_const _) hi.integrableOn measurableSet_closedBall
    fun y hy => ?_
  linarith only [hx, (abs_le.mp (hl y x)).1, mem_closedBall.mp hy]

/-- Explicit uniform control for the nonnegative slack functions. -/
theorem uniform_of_cubic_integral {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (s : Boundary → ℝ) (hs : Continuous s) (hn : ∀ x, 0 ≤ s x)
    (hl : ∀ x y, |s x - s y| ≤ 8 * dist x y) (hi : (∫ x, s x ∂μ) < ε^3 / 2048) :
    ∀ x, s x < ε :=
  fun x => lt_of_not_ge fun hx => hi.not_ge (integral_of_peak hε hε1 s hs hn hl x hx)

/-- A direct lower bound for an open ball, using the closed half-radius ball. -/
theorem ball_mass (x : Boundary) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    r^2/16 ≤ μ.real (ball x r) := by
  rw [show r^2/16 = (r/2)^2/4 by ring]
  exact (closedBall_mass x (half_pos hr) ((half_lt_self hr).le.trans hr1)).trans
    (measureReal_mono (closedBall_subset_ball (half_lt_self hr)))

end K3
