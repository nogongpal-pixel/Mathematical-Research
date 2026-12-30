module

public import MirrorPeriods.Moments.Prepend
public import MirrorPeriods.Moments.Strict

/-!
# Strict Hausdorff inequalities with complementary parameters
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

open PowerSeries

@[simp] theorem const_θ (f : PS) : constantCoeff (θ f) = 0 := by simp [θ]

variable (s : List ℝ)

theorem log_one : coeff 1 (logMap s) = coeff 1 (companion s) := by
  simpa [coeff_product, lower, coeff_zero_eq_constantCoeff_apply]
    using congrArg (coeff 1) (logMap_mul s)

theorem log_two : coeff 2 (logMap s) =
    coeff 2 (companion s) - coeff 1 (period s) * coeff 1 (companion s) := by
  have he := congrArg (coeff 2) (logMap_mul s)
  simpa [coeff_product, lower, sum_range_succ, coeff_zero_eq_constantCoeff_apply,
    log_one, eq_sub_iff_add_eq, mul_comm, add_comm] using he

theorem unit_one : coeff 1 (unitMap s) = coeff 1 (companion s) := by
  simpa [coeff_product, lower, coeff_zero_eq_constantCoeff_apply, coeff_θ, log_one]
    using congrArg (coeff 1) (unitMap_θ s)

theorem unit_gap :
    diff (unitMap s) 1 1 = bend (coeff 1 (companion s)) - coeff 2 (companion s) +
      coeff 1 (period s) * coeff 1 (companion s) := by
  have he := congrArg (coeff 2) (unitMap_θ s)
  simp [coeff_product, lower, sum_range_succ, coeff_zero_eq_constantCoeff_apply,
    coeff_θ, unit_one, log_one, log_two] at he
  rw [diff, diff, diff, unit_one, bend]
  linarith only [he]

theorem FirstTwo.gap {s : List ℝ} (h : FirstTwo s) :
    0 < diff (unitMap s) 1 1 := by
  unfold FirstTwo at h
  exact (add_pos (sub_pos.mpr h.gap) (mul_pos h.pos h.dpos)).trans_eq (unit_gap s).symm

theorem Good.positive {s : List ℝ} {a : ℝ} (h : Good a s) : Strict (unitMap (family s a)) :=
  h.nonnegative.strict h.firstTwo.gap

end MirrorPeriods.Moments
