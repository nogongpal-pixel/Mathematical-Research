module

public import MirrorPeriods.SunsetExtra.AmbientEstimate
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Holomorphic parameter integration from a common local majorant
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open Finset MeasureTheory Filter
open scoped Topology


variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {F : ℂ → α → ℂ} {z : ℂ} {s : Set ℂ} {G : α → ℝ}

theorem ae_deriv_param (hs : s ∈ 𝓝 z) (hm : ∀ w ∈ s, AEStronglyMeasurable (F w) μ)
    (hd : ∀ᵐ u ∂μ, DifferentiableAt ℂ (fun w => F w u) z) :
    AEStronglyMeasurable (fun u => deriv (fun w => F w u) z) μ := by
  classical
  let D (t : ℂ) (u : α) := if t ∈ s then (F t u - F z u)/(t-z) else 0
  refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] z) (f := D) ?_ ?_
  · intro t
    by_cases ht : t ∈ s
    · simp only [D, ite_eq_left ht]
      exact (((hm t ht).aemeasurable.sub
        (hm z (mem_of_mem_nhds hs)).aemeasurable).div_const _).aestronglyMeasurable
    simp only [D, ite_eq_right ht]
    exact aestronglyMeasurable_const
  filter_upwards [hd] with u hu
  refine hu.hasDerivAt.tendsto_slope.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds hs] with t ht
  simp [D, ht, slope_def_field]

theorem analytic_param_integral (hs : s ∈ 𝓝 z) (hm : ∀ w ∈ s, AEStronglyMeasurable (F w) μ)
    (ha : ∀ᵐ u ∂μ, AnalyticOnNhd ℂ (fun w => F w u) s)
    (hi : Integrable G μ) (hb : ∀ᵐ u ∂μ, ∀ w ∈ s, ‖F w u‖ ≤ G u) :
    AnalyticAt ℂ (fun w => ∫ u, F w u ∂μ) z := by
  refine DifferentiableOn.analyticAt (s := interior s) ?_ (interior_mem_nhds.mpr hs)
  intro w hw
  have hs' := mem_interior_iff_mem_nhds.mp hw
  obtain ⟨d, hd, hds⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs'
  let r := d/2
  have hr : 0 < r := half_pos hd
  have hs₁ (t : ℂ) (ht : t ∈ Metric.ball w r) : Metric.closedBall t r ⊆ s := by
    refine (Metric.closedBall_subset_closedBall' ?_).trans hds
    exact (add_le_add_right (Metric.mem_ball.mp ht).le r).trans_eq (add_halves d)
  have hs₂ : Metric.ball w r ⊆ s :=
    fun t ht => hs₁ t ht (Metric.mem_closedBall_self hr.le)
  have hme := ae_deriv_param hs' hm (ha.mono fun _ hu =>
    (hu w (interior_subset hw)).differentiableAt)
  have hfi : Integrable (F w) μ := hi.mono' (hm w (interior_subset hw))
    (hb.mono fun _ hu => hu w (interior_subset hw))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun t u => deriv (fun v => F v u) t) (Metric.ball_mem_nhds _ hr)
    ((eventually_mem_set.mpr hs').mono hm) hfi hme ?_ (hi.div_const r)
      ?_).2.differentiableAt.differentiableWithinAt
  · filter_upwards [ha, hb] with u hu hb' t ht
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr ?_ ?_
    · refine DifferentiableOn.diffContOnCl ?_
      exact fun v hv => (hu v (hs₁ t ht (Metric.closure_ball_subset_closedBall hv))).differentiableAt
        |>.differentiableWithinAt
    exact fun v hv => hb' v (hs₁ t ht (Metric.sphere_subset_closedBall hv))
  filter_upwards [ha] with u hu t ht
  exact (hu t (hs₂ ht)).differentiableAt.hasDerivAt

abbrev posAxis : Measure ℝ := volume.restrict (Set.Ioi (0:ℝ))
abbrev quadrant : Measure (ℝ × ℝ) := posAxis.prod posAxis

theorem ae_posAxis : ∀ᵐ x ∂posAxis, 0 < x := ae_restrict_mem measurableSet_Ioi

theorem ae_quadrant : ∀ᵐ p ∂quadrant, 0 < p.1 ∧ 0 < p.2 := by
  rw [quadrant, posAxis, Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)

end MirrorPeriods.Sunset