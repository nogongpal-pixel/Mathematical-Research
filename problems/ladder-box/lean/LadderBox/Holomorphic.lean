import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import LadderBox.Polynomial

open MeasureTheory Filter Metric Set Asymptotics
open scoped Topology
noncomputable section

namespace LadderBox

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Uniform domination of the integrands on an open disk gives analyticity.
The derivative bound is deduced by a Cauchy estimate on smaller circles. -/
theorem analytic_integral_disk {F : ℂ → Ω → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hm : ∀ z, AEStronglyMeasurable (F z) μ)
    (hd : ∀ᵐ w ∂μ, Differentiable ℂ (fun z => F z w))
    {B : Ω → ℝ} (hb : Integrable B μ)
    (hu : ∀ᵐ w ∂μ, ∀ z ∈ ball c R, ‖F z w‖ ≤ B w) :
    AnalyticAt ℂ (fun z => ∫ w, F z w ∂μ) c := by
  refine DifferentiableOn.analyticAt (s := ball c R) (fun z hz => ?_) (ball_mem_nhds _ hR)
  let r := (R - dist z c) / 3
  have hr : 0 < r := div_pos (sub_pos.mpr (mem_ball.mp hz)) (by norm_num)
  let F' : ℂ → Ω → ℂ := fun u w => deriv (fun v => F v w) u
  have hder : AEStronglyMeasurable (F' z) μ :=
    aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0 : ℂ))
      (f := fun t w => t⁻¹ • (F (z + t) w - F z w))
      (fun t => ((hm (z+t)).sub (hm z)).const_smul t⁻¹)
      (hd.mono fun w hw => (hw z).hasDerivAt.tendsto_slope_zero)
  have hb' : ∀ᵐ w ∂μ, ∀ u ∈ ball z r, ‖F' u w‖ ≤ B w / r :=
    (hd.and hu).mono fun w hw u hu' =>
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hw.1.diffContOnCl
        fun v hv => hw.2 v (mem_ball.mpr (by
          have he : dist v u = r := mem_sphere.mp hv
          have he' : dist u z < r := mem_ball.mp hu'
          have hzc : dist z c < R := mem_ball.mp hz
          linarith [dist_triangle v u c, dist_triangle u z c, show r = (R - dist z c) / 3 from rfl]))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') hr
    (Eventually.of_forall hm) (hb.mono' (hm z) (hu.mono fun w hw => hw z hz)) hder
    hb' (hb.div_const r) (hd.mono fun w hw u _ => (hw u).hasDerivAt)).2.differentiableAt.differentiableWithinAt

variable {ι : Type*} [DecidableEq ι] {n : ℕ}

/-- The unscaled integral for a nonempty collection of active gaps.
The factors of q from the corresponding densities are left out. -/
def activeIntegral (μ : Measure Ω) (S : Finset ι) (W : ℂ → Ω → ℂ)
    (P : Ω → Fin n → Finset ι → ℝ) (q : ℂ) : ℂ :=
  ∫ w, W q w * gapDelta (fun J =>
    Complex.exp (-2 * q * ((∑ i, Real.log (P w i J) : ℝ) : ℂ))) S ∂μ

theorem activeIntegral_zero {S : Finset ι} (hS : S.Nonempty)
    (W : ℂ → Ω → ℂ) (P : Ω → Fin n → Finset ι → ℝ) :
    activeIntegral μ S W P 0 = 0 := by
  obtain ⟨j, hj⟩ := hS
  have h : gapDelta (fun _ : Finset ι => (1 : ℂ)) S = 0 :=
    calc
      _ = gapDelta (fun _ => (1 : ℂ)) (insert j (S.erase j)) :=
        congrArg _ (Finset.insert_erase hj).symm
      _ = _ := (gapDelta_insert _ (Finset.notMem_erase j S)).trans (by simp [gapDelta])
  simp [activeIntegral, h]

/-- A sufficient condition for holomorphy of one integrated face. The
majorant is required only for the weight times powers of the gap variables
and coefficient sum. No bound on derivatives is assumed. -/
theorem analytic_activeIntegral {S : Finset ι} (hS : S.Nonempty)
    {W : ℂ → Ω → ℂ} (hm : ∀ q, Measurable (W q))
    (hd : ∀ w, Differentiable ℂ (fun q => W q w))
    {P : Ω → Fin n → Finset ι → ℝ} (hp : ∀ i J, Measurable fun w => P w i J)
    {R η : ℝ} (hR : 0 < R) (hη : 0 < η) (he : η ≤ 1)
    {B : Ω → ℝ} (hb : Integrable B μ)
    (hc : ∀ᵐ w ∂μ, ∃ (y : ι → ℝ) (K : ℝ), 0 ≤ K ∧ (∀ j ∈ S, 0 ≤ y j) ∧
      (∀ i, ∀ J ⊆ S, 1 ≤ P w i J ∧ P w i J ≤ 1 + K) ∧
      (∀ i, ∀ j ∈ S, ∀ J ⊆ S.erase j,
        P w i J ≤ P w i (insert j J) ∧ P w i (insert j J) ≤ P w i J + K * y j) ∧
      (∀ q : ℂ, ‖q‖ < R → ‖W q w‖ * (1+K) ^ (2 * n * ‖q‖ + η) *
        (∏ j ∈ S, y j ^ (η / S.card)) ≤ B w)) :
    AnalyticAt ℂ (activeIntegral μ S W P) 0 := by
  refine analytic_integral_disk hR (fun q => ?_) (Eventually.of_forall fun w => ?_)
    (hb.const_mul (2 ^ (S.card - 1) * (2 * n / η * R))) ?_
  · exact ((hm q).mul (Finset.measurable_sum S.powerset fun J _ =>
      measurable_const.mul (measurable_const.mul
        (Finset.measurable_sum Finset.univ fun i _ => (hp i J).log).complex_ofReal).cexp)).aestronglyMeasurable
  · exact (hd w).mul (Differentiable.fun_sum fun J _ =>
      (differentiable_const _).mul (((differentiable_const _).mul differentiable_id).mul
        (differentiable_const _)).cexp)
  · refine hc.mono fun w hw q hq => ?_
    obtain ⟨y, K, hK, hy, hP, hi, hu⟩ := hw
    have hqr : ‖q‖ < R := mem_ball_zero_iff.mp hq
    have hh := gapDelta_log_sum_le q hS hK hη he hy hP hi
    have hprod := Finset.prod_nonneg (s := S) (f := fun j => y j ^ (η / S.card))
      (fun j hj => Real.rpow_nonneg (hy j hj) _)
    have hw := hu q hqr
    have hBw : 0 ≤ B w := le_trans (by positivity) hw
    calc
      _ ≤ _ := (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left hh (norm_nonneg _))
      _ = 2 ^ (S.card - 1) * (2 * n / η * ‖q‖) *
          (‖W q w‖ * (1+K) ^ (2 * n * ‖q‖ + η) * (∏ j ∈ S, y j ^ (η / S.card))) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqr.le
        (by positivity)) (by positivity)) hw (by positivity) (by positivity)

/-- Each nonempty face vanishes to at least one order more than its
cardinality, because the mixed difference at zero cancels exactly. -/
theorem activeIntegral_order {S : Finset ι} (hS : S.Nonempty)
    {W : ℂ → Ω → ℂ} {P : Ω → Fin n → Finset ι → ℝ}
    (ha : AnalyticAt ℂ (activeIntegral μ S W P) 0) :
    (fun q : ℂ => q ^ S.card * activeIntegral μ S W P q)
      =O[𝓝 0] (fun q => q ^ (S.card + 1)) := by
  simpa only [activeIntegral_zero hS, sub_zero, pow_succ] using
    (isBigO_refl (fun q : ℂ => q ^ S.card) (𝓝 0)).mul ha.differentiableAt.isBigO_sub

/-- At the origin every support of size at least three can be absorbed
into the fourth-order remainder. -/
theorem face_order_four {F : ℂ → ℂ} {m : ℕ} (hm : 3 ≤ m)
    (hf : F =O[𝓝 0] fun z => z) :
    (fun z : ℂ => z ^ m * F z) =O[𝓝 0] (fun z => z ^ 4) :=
  ((isBigO_refl (fun z : ℂ => z ^ m) (𝓝 0)).mul hf).trans <|
    IsBigO.of_bound 1 <| (eventually_mem_set.mpr (ball_mem_nhds _ zero_lt_one)).mono
      fun z hz => by
        simpa only [one_mul, ← pow_succ, norm_pow] using
          pow_le_pow_of_le_one (norm_nonneg z) (mem_ball_zero_iff.mp hz).le
            (Nat.succ_le_succ hm)

/-- Holomorphic dependence of a real exponential tilt on the whole open
strip between two integrable real slices. This applies to the Schwinger
integral before changing logarithmic coordinates. -/
theorem analytic_tilt_strip {g a : Ω → ℝ} (hg : Measurable g) (ha : Measurable a)
    {u v : ℝ} (hu : Integrable (fun w => |g w| * Real.exp (u * a w)) μ)
    (hv : Integrable (fun w => |g w| * Real.exp (v * a w)) μ)
    (z : ℂ) (hzu : u < z.re) (hzv : z.re < v) :
    AnalyticAt ℂ (fun q : ℂ => ∫ w, (g w : ℂ) * Complex.exp (q * (a w : ℂ)) ∂μ) z := by
  refine analytic_integral_disk (R := min (z.re - u) (v - z.re))
    (lt_min (sub_pos.mpr hzu) (sub_pos.mpr hzv))
    (fun q => (hg.complex_ofReal.mul (measurable_const.mul ha.complex_ofReal).cexp).aestronglyMeasurable)
    (Eventually.of_forall fun w => (differentiable_const _).mul
      (differentiable_id.mul (differentiable_const _)).cexp)
    (hu.add hv) (Eventually.of_forall fun w q hq => ?_)
  have h := abs_lt.mp <| (Complex.abs_re_le_norm (q - z)).trans_lt
    (show ‖q - z‖ < _ from (dist_eq_norm q z) ▸ mem_ball.mp hq)
  have h₁ : u ≤ q.re := by linarith [h.1, Complex.sub_re q z, min_le_left (z.re-u) (v-z.re)]
  have h₂ : q.re ≤ v := by linarith [h.2, Complex.sub_re q z, min_le_right (z.re-u) (v-z.re)]
  simp only [Pi.add_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ← mul_add]
  exact mul_le_mul_of_nonneg_left ((le_total (a w) 0).elim
    (fun hneg => (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right h₁ hneg)).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le))
    (fun hpos => (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h₂ hpos)).trans
      (le_add_of_nonneg_left (Real.exp_pos _).le))) (abs_nonneg _)

end LadderBox
end
