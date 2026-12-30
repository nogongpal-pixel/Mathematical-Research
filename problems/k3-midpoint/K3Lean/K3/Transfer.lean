import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

open Filter MeasureTheory Set
noncomputable section
namespace K3

/-- The leading coefficient for the original cost convention. -/
def lead : ℝ := -(1 / (2 * Real.pi))
def constTerm : ℝ := (1 / 2 - Real.log 4) / (2 * Real.pi)
def closedKernel (h : ℝ) : ℝ :=
  h ^ 2 / (4 * Real.pi) * (Real.log (h / 4) + 1 / 2)

/-- Explicit finite scale remainder with a uniform constant. -/
theorem scaled_error {k f C : ℝ} (hk : 0 < k) (hs : 1 ≤ Real.sqrt (Real.log k))
    (e : |f / 2 - closedKernel k⁻¹| ≤ C * (k⁻¹)^2 * Real.sqrt (Real.log k)) :
    |k ^ 2 * f - Real.log k * lead| ≤ (2 * C + |constTerm|) * Real.sqrt (Real.log k) := by
  have hp := Real.pi_pos
  have identity : k ^ 2 * f - Real.log k * lead =
      2 * k ^ 2 * (f / 2 - closedKernel k⁻¹) + constTerm := by
    unfold closedKernel lead constTerm
    rw [Real.log_div (inv_ne_zero hk.ne') (by norm_num : (4 : ℝ) ≠ 0), Real.log_inv]
    field_simp
    ring
  rw [identity]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (show 0 < 2 * k ^ 2 by positivity)]
  refine (add_le_add (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 2 * k ^ 2)) (le_mul_of_one_le_right (abs_nonneg constTerm) hs)).trans (le_of_eq ?_)
  field_simp

/-- Transfer an additive comparison error at half cost to the original limit. -/
theorem transfer {k f : ℕ → ℝ} {C : ℝ} (kt : Tendsto k atTop atTop)
    (est : ∀ᶠ n in atTop,
      |f n / 2 - closedKernel (k n)⁻¹| ≤ C * ((k n)⁻¹) ^ 2 * Real.sqrt (Real.log (k n))) :
    Tendsto (fun n => k n ^ 2 * f n / Real.log (k n)) atTop (nhds lead) := by
  have lt : Tendsto (fun n => Real.log (k n)) atTop atTop := Real.tendsto_log_atTop.comp kt
  have st := Real.tendsto_sqrt_atTop.comp lt
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_const_nhds (x := 2 * C + |constTerm|) |>.div_atTop st) (.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [est, kt.eventually (eventually_gt_atTop 0), lt.eventually (eventually_gt_atTop 0), st.eventually (eventually_ge_atTop 1)] with n e hk hl hs
  change 1 ≤ Real.sqrt (Real.log (k n)) at hs
  rw [Real.norm_eq_abs, div_sub' hl.ne', abs_div, abs_of_pos hl]
  change _ ≤ _ / Real.sqrt (Real.log (k n))
  apply (div_le_iff₀ hl).mpr
  refine (scaled_error hk hs e).trans (le_of_eq ?_)
  have hs0 : 0 < Real.sqrt (Real.log (k n)) := Real.sqrt_pos.2 hl
  field_simp
  rw [Real.sq_sqrt hl.le]

/-- The quantitative estimate, in the original cost convention. -/
theorem transferBigO {k f : ℕ → ℝ} {C : ℝ} (kt : Tendsto k atTop atTop)
    (est : ∀ᶠ n in atTop,
      |f n / 2 - closedKernel (k n)⁻¹| ≤ C * ((k n)⁻¹) ^ 2 * Real.sqrt (Real.log (k n))) :
    Asymptotics.IsBigO atTop (fun n => f n - lead * Real.log (k n) / k n ^ 2)
      (fun n => Real.sqrt (Real.log (k n)) / k n ^ 2) := by
  apply Asymptotics.IsBigO.of_bound (2 * C + |constTerm|)
  have st := Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp kt)
  filter_upwards [est, kt.eventually (eventually_gt_atTop 0), st.eventually (eventually_ge_atTop 1)] with n e hk hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ Real.sqrt (Real.log (k n)) / k n ^ 2 by positivity)]
  rw [sub_div' (pow_ne_zero 2 hk.ne'), abs_div, abs_of_pos (show 0 < k n ^ 2 by positivity)]
  rw [mul_comm (f n), mul_comm lead, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (scaled_error hk hs e) (sq_nonneg _)

end K3
