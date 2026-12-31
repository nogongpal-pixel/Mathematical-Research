module

public import MirrorPeriods.MomentsExtra.SmallPower

/-!
# An absolutely continuous representation for the logarithm and its shifted coefficients
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Moments

open Finset PowerSeries Filter
open scoped Topology
open MeasureTheory
open scoped Real


variable {s : List ℝ} {τ : ℝ} {z : ℂ}

theorem UnitParams.power_shift (hs : UnitParams s) (hτ : τ ∈ Set.Ioc (0:ℝ) 1)
    (hz : z ∈ slit) : (powerFn s τ z - 1) / (τ:ℂ) = z * Vtransform (shiftDensity s τ) z := by
  rw [hs.eta_power hτ hz, ← Vtransform_eq, Vtransform,
    clip_axis.shift (hs.eta_integrable hτ) hz, hs.mass_one hτ, Complex.ofReal_one,
    add_sub_cancel_left, mul_div_assoc]
  congr 1
  rw [stieltjes, ← integral_div, Vtransform_eq]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  simp only [clip_eq hu, shiftDensity, Complex.ofReal_div]
  rw [div_mul_eq_mul_div]

theorem UnitParams.shift_transform_limit (hs : UnitParams s) (hz : z ∈ slit) :
    Tendsto (fun τ => Vtransform (shiftDensity s τ) z)
      (𝓝[>] 0) (𝓝 (Vtransform (rho s) z)) := by
  simp only [Vtransform, stieltjes]
  have hi := clip_axis.integrable hs.shift_integrable hz
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi.norm ?_
  · refine Eventually.of_forall (fun τ => ?_)
    have hc : ContinuousOn (shiftDensity s τ) V :=
      ((hs.eta_cont τ).mul continuousOn_id).div_const τ
    exact ((Complex.continuous_ofReal.comp_continuousOn hc).aestronglyMeasurable
      measurableSet_Ioo).mul (clip_axis.meas_resolv z).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT half_admissible.1] with τ hτ
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    simp only [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right ((hs.shift_bound hτ hu).trans (le_abs_self _))
      (norm_nonneg _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (hs.shift_limit hu)).mul
    tendsto_const_nhds

theorem UnitParams.log_eq_Vtransform (hs : UnitParams s) (hz : z ∈ slit) :
    logFn s z = z * Vtransform (rho s) z := by
  refine tendsto_nhds_unique (tendsto_power_zero s z)
    ((tendsto_const_nhds.mul (hs.shift_transform_limit hz)).congr' ?_)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with τ hτ
  exact (hs.power_shift hτ hz).symm

/-- The integral representation for H holds throughout the slit plane. -/
theorem UnitParams.log_integral (hs : UnitParams s) (hz : z ∈ slit) :
    logFn s z = ∫ u in V, z * (rho s u:ℂ) / (1 - z*u) := by
  rw [hs.log_eq_Vtransform hz, Vtransform_eq, ← integral_const_mul]
  simp only [resolv, div_eq_mul_inv, mul_assoc]

theorem UnitParams.rho_coeff (hs : UnitParams s) (m : ℕ) :
    coeff (m+1) (logMap s) = ∫ u in V, rho s u * u^m := by
  have he : logFn s =ᶠ[𝓝 0] fun z => id z * Vtransform (rho s) z := by
    filter_upwards [slit_open.mem_nhds zero_mem_slit] with z hz
    exact hs.log_eq_Vtransform hz
  have ha : AnalyticAt ℂ (Vtransform (rho s)) 0 :=
    clip_axis.analytic hs.rho_integrable _ zero_mem_slit
  apply Complex.ofReal_injective
  rw [← coeff_complexify, ← hs.log_taylor, taylor_congr he, taylor_mul analyticAt_id ha,
    taylor_id, coeff_succ_X_mul, Vtransform_coeff hs.rho_integrable]

end MirrorPeriods.Moments
