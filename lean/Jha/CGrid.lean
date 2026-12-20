import Jha.CDefs
import Mathlib.Algebra.Field.ZMod

/-! Finite WZ summation over a rectangle and a triangle. -/
namespace Jha.C
open Finset

/-- On the reflected boundary the two sums cancel, leaving twice the
contribution of the column at 1. -/
theorem grid {p m : ℕ} [Fact p.Prime] (hp : 5 < p) (u v : ℕ → ℕ → ZMod p)
    (hw : ∀ n < m, ∀ k, 1 ≤ k → k ≤ m → v n (k+1) - v n k = u (n+1) k - u n k)
    (ht : ∀ k, 1 ≤ k → k ≤ m → u m k = 0)
    (hb : (∑ i ∈ range m, u 0 (i+1)) = 0)
    (hr : ∀ n < m, v n (m+1) = u n (m-n) - v n (m-n)) :
    (∑ n ∈ range m, v n 1) = 0 := by
  let row (n k : ℕ) := ∑ i ∈ range k, u n (i+1)
  have step (n : ℕ) (hn : n < m) (k : ℕ) (hk : k ≤ m) :
      row (n+1) k - row n k = v n (k+1) - v n 1 := by
    unfold row
    rw [← sum_sub_distrib]
    refine Eq.trans ?_ (sum_range_sub (fun i => v n (i+1)) k)
    apply sum_congr rfl
    intro i hi
    exact (hw n hn (i+1) (by omega) (by have := mem_range.mp hi; omega)).symm
  let s (n : ℕ) := row n m + row n (m-n)
  have ds (n : ℕ) (hn : n < m) : s (n+1) - s n = -2 * v n 1 := by
    have rectangle := step n hn m le_rfl
    rw [hr n hn] at rectangle
    have triangle := step n hn (m-(n+1)) (by omega)
    have edge : row n (m-n) = row n (m-(n+1)) + u n (m-n) := by
      rw [show m-n = m-(n+1)+1 by omega]
      exact sum_range_succ _ _
    rw [show m-(n+1)+1 = m-n by omega] at triangle
    unfold s
    linear_combination rectangle + triangle - edge
  have sm : s m = 0 := by
    have rm : row m m = 0 := by
      apply sum_eq_zero
      intro i hi
      exact ht (i+1) (by omega) (by have := mem_range.mp hi; omega)
    simp [s, rm, show row m 0 = 0 by simp [row]]
  have s0 : s 0 = 0 := by simp [s, row, hb]
  have hsum := sum_range_sub s m
  rw [sm, s0, sub_zero, sum_congr rfl (fun n hn => ds n (mem_range.mp hn)), ← mul_sum] at hsum
  have ne : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  exact (mul_eq_zero.mp hsum).resolve_left (neg_ne_zero.mpr ne)

end Jha.C
