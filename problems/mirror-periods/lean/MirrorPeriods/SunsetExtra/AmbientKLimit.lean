module

public import MirrorPeriods.SunsetExtra.AmbientKReflect
public import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# The Bessel logarithm and Euler's constant
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open Finset MeasureTheory Filter
open scoped Topology
open Set


theorem kTail_limit :
    Tendsto (fun u : ℝ => ∫ x, (Ioi u).indicator (kTail u) x ∂posAxis)
      (𝓝[>] 0) (𝓝 (-(Real.eulerMascheroniConstant:ℂ))) := by
  let f (x : ℝ) := ((Real.log x * Real.exp (-x) : ℝ) : ℂ)
  have he : (∫ x, f x ∂posAxis) = -(Real.eulerMascheroniConstant:ℂ) := by
    unfold f
    rw [integral_complex_ofReal, posAxis, Real.eulerMascheroniConstant_eq_neg_integral_log]
    simp
  rw [← he]
  refine tendsto_integral_filter_of_dominated_convergence (logMass 0 1 1)
    (Eventually.of_forall fun u => ((kTail_meas u).indicator measurableSet_Ioi).aestronglyMeasurable)
    ?_ (logMass_int _ _ zero_lt_one) ?_
  · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    filter_upwards [ae_posAxis] with x hx
    by_cases ht : x ∈ Ioi u
    · rw [indicator_of_mem ht]
      simpa [logMass, logSize] using kTail_bound hu ht
    rw [indicator_of_notMem ht, norm_zero]
    exact logMass_nonneg _ _ _ hx.le
  filter_upwards [ae_posAxis] with x hx
  have hc : Continuous (fun t => kTail t x) := by unfold kTail kCore; fun_prop
  have h₀ : kTail 0 x = f x := by simp [kTail, kCore, f, Complex.ofReal_exp]
  rw [← h₀]
  refine (hc.continuousWithinAt (s := Ioi 0) (x := (0:ℝ))).tendsto.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)] with t ht
  exact (indicator_of_mem ht _).symm

theorem kULog_limit :
    Tendsto (fun u : ℝ => (Real.log u:ℂ) * u) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (logMass_zero 0 1 0)
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  simp [logMass, logSize, mul_comm, abs_of_pos hu]

theorem kLog_cancel {f : ℂ → ℂ} (hf : DifferentiableAt ℂ f 0) :
    Tendsto (fun u : ℝ => (Real.log u:ℂ) * (f u - f 0)) (𝓝[>] 0) (𝓝 0) := by
  have hc : Tendsto Complex.ofReal (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact Complex.ofReal_ne_zero.mpr ht.ne'
  have h := kULog_limit.mul (hf.hasDerivAt.tendsto_slope.comp hc)
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  simp only [Function.comp_apply, slope_def_field, sub_zero]
  have hn := Complex.ofReal_ne_zero.mpr hu.ne'
  field_simp

theorem besselK_square_limit :
    Tendsto (fun u : ℝ => besselK (u^2:ℝ) + (Real.log u:ℂ))
      (𝓝[>] 0) (𝓝 (-(Real.eulerMascheroniConstant:ℂ))) := by
  have hf : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (-2*z)) 0 := by fun_prop
  have ht := kTail_limit.sub (kLog_cancel hf)
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  rw [integral_indicator measurableSet_Ioi, posAxis, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hu.le), kTail_ibp hu, mul_zero, Complex.exp_zero]
  ring

theorem besselK_limit :
    Tendsto (fun u : ℝ => besselK u + (Real.log u:ℂ)/2)
      (𝓝[>] 0) (𝓝 (-(Real.eulerMascheroniConstant:ℂ))) := by
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (Real.continuous_sqrt.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact Real.sqrt_pos_of_pos ht
  refine (besselK_square_limit.comp hs).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  rw [Function.comp_apply, Real.sq_sqrt hu.le, Real.log_sqrt hu.le]
  simp

end MirrorPeriods.Sunset