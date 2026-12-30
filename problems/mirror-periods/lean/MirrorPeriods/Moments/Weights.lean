module

public import MirrorPeriods.Moments.Increasing

/-!
# Positive q-beta weights and their generating equation
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

open PowerSeries

structure Param (q u : ℝ) : Prop where
  grid : Inside q
  param : Inside u
  gt : q < u

def weight (q u : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => (u - q^(n+1)) / (1-q^(n+1)) * weight q u n

variable {q u v : ℝ}

theorem Inside.power (hq : Inside q) (n : ℕ) : Inside (q^(n+1)) := by
  simpa only [pow_succ'] using hq.scale hq n

theorem Param.step (h : Param q u) (n : ℕ) :
    0 < (u-q^(n+1))/(1-q^(n+1)) ∧ (u-q^(n+1))/(1-q^(n+1)) ≤ u := by
  have ht : q^(n+1) < u := lt_of_le_of_lt
    ((pow_le_pow_of_le_one h.grid.pos.le h.grid.lt.le (Nat.succ_pos n)).trans_eq (pow_one q)) h.gt
  refine ⟨div_pos (sub_pos.mpr ht) (h.grid.power n).sub, (div_le_iff₀ (h.grid.power n).sub).mpr ?_⟩
  simpa only [mul_sub, mul_one, sub_le_sub_iff_left] using
    mul_le_of_le_one_left (h.grid.power n).pos.le h.param.lt.le

theorem Param.positive (h : Param q u) (n : ℕ) : 0 < weight q u n := by
  exact Nat.rec (motive := fun m => 0 < weight q u m) one_pos
    (fun m ih => mul_pos (h.step m).1 ih) n

theorem Param.bound (h : Param q u) (n : ℕ) : weight q u n ≤ u^n := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    rw [weight, pow_succ' u]
    exact mul_le_mul (h.step n).2 ih (h.positive n).le h.param.pos.le

theorem Param.decreases (h : Param q u) (hv : Inside v) (huv : u ≤ v) :
    Antitone (tilt (weight q u) v) := by
  refine antitone_nat_of_succ_le fun n => ?_
  rw [tilt, tilt, weight, pow_succ' v, ← div_div, div_le_div_iff_of_pos_right (pow_pos hv.pos _),
    div_le_iff₀ hv.pos, mul_comm _ v]
  exact mul_le_mul_of_nonneg_right ((h.step n).2.trans huv) (h.positive n).le

theorem Param.recur (h : Param q u) (n : ℕ) :
    (1-q^(n+1)) * weight q u (n+1) = (u-q^(n+1)) * weight q u n := by
  rw [weight, ← mul_assoc, mul_div_cancel₀ _ (h.grid.power n).sub.ne']

theorem Param.equation (h : Param q u) :
    line u * PowerSeries.mk (weight q u) = line q * rescale q (PowerSeries.mk (weight q u)) := by
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero =>
    simp only [coeff_zero_eq_constantCoeff_apply, map_mul, const_line, one_mul,
      ← coeff_zero_eq_constantCoeff_apply (rescale q _), coeff_rescale, pow_zero]
  | succ n =>
    simp only [coeff_line, coeff_mk, coeff_rescale]
    rw [← mul_assoc, ← pow_succ']
    linarith only [h.recur n]

end MirrorPeriods.Moments
