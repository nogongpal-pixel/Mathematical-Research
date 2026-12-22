import Counts

/-!
Count cells using their arm length and their zero-based row index
from the bottom of a block of equal parts.
-/

noncomputable section
open Finset
namespace Hook

/-- When k > a these are the shorter rows reaching column k − a. -/
def below (k a : ℕ) (x : Multiset ℕ) : ℕ :=
  ((List.range a).map (fun j => x.count (k-(j+1)))).sum

/-- Cells with hook length t and arm a in rows of length k. -/
def cells (k a t : ℕ) (x : Multiset ℕ) : ℝ :=
  ((range (x.count k)).filter (fun r => a + below k a x + r + 1 = t)).card

theorem cells_eq (k a t : ℕ) (x : Multiset ℕ) :
    cells k a t x = if below k a x < t-a ∧ t-a ≤ below k a x + x.count k
      then 1 else 0 := by
  unfold cells
  split
  · have h :
        ((range (x.count k)).filter (fun r => a + below k a x + r + 1 = t)) =
          {t - a - below k a x - 1} := by
      ext r
      rw [mem_filter, mem_range, mem_singleton]
      omega
    rw [h, card_singleton, Nat.cast_one]
  · have h :
        ((range (x.count k)).filter (fun r => a + below k a x + r + 1 = t)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro r hr
      rw [mem_filter, mem_range] at hr
      omega
    rw [h, card_empty, Nat.cast_zero]

theorem cells_zero {k a t : ℕ} {x : Multiset ℕ} (h : k ∉ x) : cells k a t x = 0 := by
  simp [cells, Multiset.count_eq_zero_of_notMem h]

end Hook
