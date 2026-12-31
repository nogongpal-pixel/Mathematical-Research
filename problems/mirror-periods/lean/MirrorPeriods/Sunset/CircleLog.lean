module

public import MirrorPeriods.Sunset.Haar
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.Separation.Connected

/-!
# Logarithms on a single angular fiber

Circle averages are taken with normalized angular measure. Factoring a quadratic
detects all possible logarithmic singularities of a squared norm on this fiber.
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology
open Real

open scoped ComplexConjugate

theorem angular_volume : (volume : Measure Phase) = angular := by
  simp only [Phase, angular, AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

theorem step_injective : Function.Injective step :=
  Circle.coe_injective.comp (AddCircle.injective_toCircle one_ne_zero)

theorem step_avoid (a : ℂ) : ∀ᵐ t ∂angular, step t ≠ a := by
  rw [ae_iff]
  simp only [not_not]
  have : Nontrivial (Set.Ioc (0 : ℝ) (0 + 1)) := by
    apply Set.nontrivial_coe_sort.mpr
    exact ⟨1/2, by norm_num, 1, by norm_num, by norm_num⟩
  have : Nontrivial Phase := (AddCircle.equivIoc 1 0).nontrivial
  exact ((Set.subsingleton_singleton (a := a)).preimage step_injective).measure_zero angular

theorem step_mk (s : ℝ) : step (s : Phase) = circleMap 0 1 (2 * π * s) := by
  simp [step, AddCircle.toCircle_apply_mk, Circle.coe_exp, circleMap]

theorem integral_step (f : ℂ → ℝ) : ∫ t, f (step t) ∂angular = circleAverage f 0 1 := by
  rw [← angular_volume, ← UnitAddCircle.intervalIntegral_preimage 0]
  simpa only [step_mk, zero_add, circleAverage, mul_zero, mul_one] using
    intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
      (fun x => f (circleMap 0 1 x)) Real.two_pi_pos.ne'

theorem integrable_step {f : ℂ → ℝ} (hf : CircleIntegrable f 0 1) (hm : Measurable f) :
    Integrable (fun t => f (step t)) angular := by
  rw [← angular_volume]
  apply ((UnitAddCircle.measurePreserving_mk 0).integrable_comp
    (hm.comp continuous_step.measurable).aestronglyMeasurable).mp
  simpa only [IntegrableOn, Function.comp_def, zero_add, step_mk, zero_div,
    div_self Real.two_pi_pos.ne'] using
      (intervalIntegrable_iff_integrableOn_Ioc_of_le
        (div_le_div_of_nonneg_right Real.two_pi_pos.le Real.two_pi_pos.le)).mp
        (((circleIntegrable_def f 0 1).mp hf).comp_mul_left (c := 2 * π))

theorem log_step_integrable (a : ℂ) : Integrable (fun t => log ‖step t - a‖) angular := by
  apply integrable_step (f := fun z => log ‖z - a‖)
  · exact circleIntegrable_log_norm_sub_const 1
  fun_prop

theorem log_step_nonneg (a : ℂ) : 0 ≤ ∫ t, log ‖step t - a‖ ∂angular := by
  rw [integral_step (fun z => log ‖z - a‖), circleAverage_log_norm_sub_const_eq_posLog]
  exact posLog_nonneg

private theorem factor_quad {a : ℂ} (ha : a ≠ 0) (b c : ℂ) :
    ∃ r s : ℂ, ∀ z : ℂ, a * z ^ 2 + b * z + c = a * (z - r) * (z - s) := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (b ^ 2 - 4 * a * c) (n := 2) (by decide)
  refine ⟨(-b + d) / (2 * a), (-b - d) / (2 * a), fun z => ?_⟩
  field_simp
  linear_combination hd

private theorem unit_quad (a z : ℂ) (hz : ‖z‖ = 1) (u : ℝ) :
    z * ↑(‖z + a‖ ^ 2 - u) = conj a * z ^ 2 + (a * conj a + 1 - ↑u) * z + a := by
  rw [Complex.ofReal_sub, Complex.ofReal_pow, ← Complex.mul_conj', map_add]
  have h : z * conj z = 1 := by simp [Complex.mul_conj', hz]
  linear_combination (z + a) * h

theorem step_factor_norm {a : ℂ} (ha : a ≠ 0) (u : ℝ) :
    ∃ r s : ℂ, ∀ t : Phase, |‖step t + a‖ ^ 2 - u| =
      ‖a‖ * ‖step t - r‖ * ‖step t - s‖ := by
  obtain ⟨r, s, h⟩ := factor_quad ((map_ne_zero (conj : ℂ →+* ℂ)).mpr ha)
    (a * conj a + 1 - ↑u) a
  refine ⟨r, s, fun t => ?_⟩
  simpa only [norm_mul, norm_step, one_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_conj] using congrArg norm ((unit_quad a _ (norm_step t) u).trans (h (step t)))

theorem step_avoid_height {a : ℂ} (ha : a ≠ 0) (u : ℝ) :
    ∀ᵐ t ∂angular, ‖step t + a‖ ^ 2 ≠ u := by
  obtain ⟨r, s, h⟩ := step_factor_norm ha u
  filter_upwards [step_avoid r, step_avoid s] with t hr hs
  rw [← sub_ne_zero, ← abs_pos, h]
  exact mul_pos (mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr (sub_ne_zero.mpr hr)))
    (norm_pos_iff.mpr (sub_ne_zero.mpr hs))

theorem step_log_split {a : ℂ} (ha : a ≠ 0) (u : ℝ) :
    ∃ r s : ℂ, (fun t => log |‖step t + a‖ ^ 2 - u|) =ᵐ[angular]
      (fun t => log ‖a‖ + log ‖step t - r‖ + log ‖step t - s‖) := by
  obtain ⟨r, s, h⟩ := step_factor_norm ha u
  refine ⟨r, s, ?_⟩
  filter_upwards [step_avoid r, step_avoid s] with t hr hs
  rw [h, log_mul (mul_ne_zero (norm_ne_zero_iff.mpr ha)
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hr))) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hs)),
    log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hr))]

theorem step_log_height_integrable {a : ℂ} (ha : a ≠ 0) (u : ℝ) :
    Integrable (fun t => log |‖step t + a‖ ^ 2 - u|) angular := by
  obtain ⟨r, s, h⟩ := step_log_split ha u
  exact (((integrable_const _).add (log_step_integrable r)).add (log_step_integrable s)).congr h.symm

theorem step_log_height_lower {a : ℂ} (ha : a ≠ 0) (u : ℝ) :
    log ‖a‖ ≤ ∫ t, log |‖step t + a‖ ^ 2 - u| ∂angular := by
  obtain ⟨r, s, h⟩ := step_log_split ha u
  rw [integral_congr_ae h,
    integral_add (f := fun t => log ‖a‖ + log ‖step t - r‖)
      ((integrable_const _).add (log_step_integrable r)) (log_step_integrable s),
    integral_add (integrable_const _) (log_step_integrable r), integral_const]
  simp only [probReal_univ, one_smul]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (log_step_nonneg r))
    (log_step_nonneg s)

end MirrorPeriods.Sunset
