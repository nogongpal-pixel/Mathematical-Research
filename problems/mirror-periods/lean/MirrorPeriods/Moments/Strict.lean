module

public import MirrorPeriods.Moments.Differences
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Strictness propagates in a nonnegative Pascal array
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

structure Pascal (d : ℕ → ℕ → ℝ) : Prop where
  nn : ∀ m k, 0 ≤ d m k
  step : ∀ m k, d m k = d (m+1) k + d m (k+1)

variable {d : ℕ → ℕ → ℝ} {k m : ℕ}

theorem Pascal.flip (h : Pascal d) : Pascal (fun i j => d j i) :=
  ⟨fun i j => h.nn j i, fun i j => (h.step j i).trans (add_comm _ _)⟩

theorem Pascal.stuck (h : Pascal d) (hz : d (m+2) k = 0) (t : ℕ) :
    d (m+2) (k+t) = 0 ∧ d (m+1) (k+t) = d (m+1) k ∧
      d m k = d m (k+t) + t * d (m+1) k := by
  induction t with
  | zero => simp [hz]
  | succ t ih =>
    rw [← Nat.add_assoc, Nat.cast_succ]
    refine ⟨le_antisymm
      ((le_add_of_nonneg_left (h.nn (m+2+1) (k+t))).trans_eq
        ((h.step (m+2) (k+t)).symm.trans ih.1)) (h.nn _ _), ?_, ?_⟩
    · linarith only [h.step (m+1) (k+t), ih.1, ih.2.1]
    linarith only [h.step m (k+t), ih.2.1, ih.2.2]

theorem Pascal.advance (h : Pascal d) (hp : 0 < d (m+1) k) : 0 < d (m+2) k := by
  by_contra! hn
  obtain ⟨t, ht⟩ := exists_nat_gt (d m k / d (m+1) k)
  exact ((div_lt_iff₀ hp).mp ht).not_ge
    ((le_add_of_nonneg_left (h.nn m (k+t))).trans_eq
      (h.stuck (le_antisymm hn (h.nn _ _)) t).2.2.symm)

theorem Pascal.row (h : Pascal d) (hp : 0 < d 1 k) (i : ℕ) : 0 < d i k := by
  exact Nat.casesOn (motive := fun n => 0 < d n k) i
    ((add_pos_of_pos_of_nonneg hp (h.nn _ _)).trans_eq (h.step 0 k).symm)
    (Nat.rec (motive := fun n => 0 < d (n+1) k) hp fun _ ih => h.advance ih)

theorem Hausdorff.strict {f : PS} (h : Hausdorff f)
    (hd : 0 < diff f 1 1) : Strict f := by
  have hp : Pascal (diff f) := by
    exact ⟨h, fun m k => by simp [diff]⟩
  exact fun i j => hp.flip.row (hp.row hd i) j

end MirrorPeriods.Moments
