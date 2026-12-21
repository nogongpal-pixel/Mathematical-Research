import LadderBox.Observables
import LadderBox.LogIntegralPlus
import LadderBox.LogCubic

/-! # The unit-ratio singleton integral -/
noncomputable section
namespace LadderBox.Obs
open Real MeasureTheory Set

theorem unit_mixed_integrable :
    Integrable (fun t => -log t * log (1+t) / t) unit := by
  have hi : Integrable (fun t => -log t) unit :=
    (intervalIntegral.intervalIntegrable_log'.neg).1.mono_set Ioo_subset_Ioc_self
  refine hi.mono' (show Measurable (fun t : ℝ => -log t * log (1+t) / t) by fun_prop).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hp := neg_nonneg.mpr (log_nonpos ht.1.le ht.2.le)
  have hb := log_nonneg (le_add_of_nonneg_right ht.1.le)
  rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg hp hb) ht.1.le), div_le_iff₀ ht.1]
  exact mul_le_mul_of_nonneg_left
    ((log_le_sub_one_of_pos (add_pos zero_lt_one ht.1)).trans_eq (by ring)) hp

theorem unit_profile (L c : ℝ) :
    (∫ s, ((L + c*log s) * log (1+s) - log (1+s)^2) / s ∂unit) =
      L * Sector.zetaNat 2 / 2 - Sector.zetaNat 3 / 4 - c*(3*Sector.zetaNat 3/4) := by
  have h (s : ℝ) : ((L + c*log s) * log (1+s) - log (1+s)^2) / s =
      L * (s⁻¹ * log (1+s)) - log (1+s)^2 / s - c * (-log s * log (1+s) / s) := by
    ring
  have h₁ := Scalar.integrable_log_plus.integrable.const_mul L
  have h₂ := Scalar.integrable_log_plus_square.integrable
  have h₃ : Integrable (fun s => L * (s⁻¹ * log (1+s)) - log (1+s)^2 / s) unit := h₁.sub h₂
  simp_rw [h]
  unfold unit
  rw [integral_sub h₃ (unit_mixed_integrable.const_mul c),
    integral_sub h₁ h₂, integral_const_mul, integral_const_mul,
    Scalar.integral_log_plus, Scalar.integral_log_plus_square, Scalar.integral_mixed_log]
  ring

end LadderBox.Obs
end
