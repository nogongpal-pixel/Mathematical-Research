module

public import MirrorPeriods.Moments.Recurrence

/-!
# The complementary pair supplies an increasing log-concave tilt
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

variable {q u v : ℝ}

theorem Inside.le (hq : Inside q) (n : ℕ) : q^(n+1) ≤ q :=
  (pow_le_pow_of_le_one hq.pos.le hq.lt.le (Nat.succ_pos n)).trans_eq (pow_one q)

theorem Partners.bounds (h : Partners q u v) (n : ℕ) :
    u ≤ ratio (pair q u v) n ∧ ratio (pair q u v) n ≤ initial q u v ∧
      ratio (pair q u v) (n+1) ≤ ratio (pair q u v) n := by
  have hq := h.first.grid
  induction n with
  | zero =>
    rw [h.step 0, pair_start]
    exact ⟨h.init_lo, le_rfl, (h.next_mono_x (hq.power 1) hq (hq.le 1)
      (h.first.param.pos.trans_le h.init_lo) le_rfl).trans_eq (next_top _ _ _ _)⟩
  | succ n ih =>
    have hlo := (h.lower_bound (hq.power (n+1)) (hq.le (n+1)) ih.1).trans_eq (h.step n).symm
    refine ⟨hlo, ih.2.2.trans ih.2.1, ?_⟩
    exact (h.step (n+1)).trans_le
      ((h.controls (hq.power (n+2)) (hq.power (n+1))
        (pow_le_pow_of_le_one hq.pos.le hq.lt.le (Nat.le_succ (n+2))) (hq.le (n+1))
        hlo ih.2.2 ih.2.1).trans_eq (h.step n).symm)

theorem Partners.ratios (h : Partners q u v) : Ratios (pair q u v) :=
  ⟨h.pos, antitone_nat_of_succ_le fun n => (h.bounds n).2.2⟩

theorem Partners.rising (h : Partners q u v) : Rising u (pair q u v) := by
  refine ⟨h.ratios, monotone_nat_of_le_succ fun n => ?_⟩
  apply (one_le_div ((h.ratios.tilted h.first.param.pos).pos n)).mp
  exact ((one_le_div h.first.param.pos).mpr (h.bounds n).1).trans_eq
    (ratio_tilt _ _ _ h.first.param.pos).symm

end MirrorPeriods.Moments
