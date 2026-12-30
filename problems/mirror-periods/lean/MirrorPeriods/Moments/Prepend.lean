module

public import MirrorPeriods.Moments.Initial

/-!
# Prepending a parameter to the period and its logarithmic companion
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

open PowerSeries
variable {c : ℝ}

theorem poch_one (c : ℝ) : poch c 1 = c := by simp [poch]
theorem poch_two (c : ℝ) : poch c 2 = second c := by
  simp [poch, second, prod_range_succ, add_comm, one_add_one_eq_two]
theorem harm_one (hc : Inside c) : poch c 1 * harm c 1 = 1-c := by
  simp [poch_one, harm, mul_sub, hc.pos.ne']
theorem harm_two (hc : Inside c) : poch c 2 * harm c 2 = secondLog c := by
  rw [poch_two, second, secondLog, harm, sum_range_succ, sum_range_one]
  simp only [Nat.cast_zero, add_zero, Nat.cast_one, div_one]
  field_simp [hc.pos.ne', (add_pos hc.pos one_pos).ne']
  ring

theorem period_cons (m : ℕ) (c : ℝ) (s : List ℝ) :
    coeff m (period (c :: s)) = poch c m * coeff m (period s) := by
  simp only [period, coeff_mk, prodAt_cons]

theorem companion_cons (m : ℕ) (c : ℝ) (s : List ℝ) :
    coeff m (companion (c :: s)) = poch c m * coeff m (companion s) +
      (poch c m * harm c m) * coeff m (period s) := by
  simp only [companion, period, coeff_mk, prodAt_cons, sumAt_cons, mul_add,
    mul_comm, mul_assoc, add_comm]

def FirstTwo (s : List ℝ) : Prop :=
  Bounds (coeff 1 (period s)) (coeff 2 (period s))
    (coeff 1 (companion s)) (coeff 2 (companion s))

theorem FirstTwo.cons {s : List ℝ} (h : FirstTwo s) (hc : Inside c) : FirstTwo (c :: s) := by
  have hb : Bounds _ _ _ _ := h
  rw [FirstTwo, period_cons, period_cons, companion_cons, companion_cons, harm_one hc,
    harm_two hc, poch_one, poch_two]
  exact hb.step hc

theorem Inside.complement (h : Inside c) : Inside (1-c) :=
  ⟨h.sub, sub_lt_self _ h.pos⟩

theorem firstTwo_pair (hc : Inside c) : FirstTwo [c,1-c] := by
  simp only [FirstTwo, period_cons, companion_cons]
  rw [harm_one hc, harm_one hc.complement, harm_two hc, harm_two hc.complement]
  simpa [period, companion, poch_one, poch_two, prodAt, sumAt] using pair_partial hc

theorem Good.firstTwo {s : List ℝ} {a : ℝ} (h : Good a s) : FirstTwo (family s a) := by
  induction s with
  | nil => exact firstTwo_pair h.base
  | cons _ _ ih => exact (ih h.drop).cons h.head.1

end MirrorPeriods.Moments
