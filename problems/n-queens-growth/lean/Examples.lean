import Residues

/-!
# Exact small counts and complete existence criterion

The finite calculation reduces to the canonical unoriented matchings.
All eight evaluations use the ordinary kernel reduction tactic decide.
Order zero counts the unique empty board.
-/
namespace QueensGrowth
open QueensGeometry

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private theorem small_pairings {k : Nat} {c : Int} (hk : k < 4) (hc : c=0 ∨ c=1) :
    B k c = if k = 2 then 0 else 1 := by
  have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl <;> rcases hc with rfl|rfl <;> decide

theorem small_count (n : Nat) (hn : n < 16) (good : n%4 ≤ 1) :
    total n = 2^(n/4) * (if n/4 = 2 then 0 else 1) := by
  rw [total, if_pos good, factor, small_pairings (by omega) (by omega)]

theorem initial_counts :
    total 0 = 1 ∧ total 1 = 1 ∧ total 4 = 2 ∧ total 5 = 2 ∧
    total 8 = 0 ∧ total 9 = 0 ∧ total 12 = 8 ∧ total 13 = 8 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    rw [small_count _ (by decide) (by decide)] <;> decide

theorem total_pos_iff (n : Nat) :
    0 < total n ↔ (n%4 = 0 ∨ n%4 = 1) ∧ n ≠ 8 ∧ n ≠ 9 := by
  by_cases good : n%4 ≤ 1
  · by_cases small : n < 16
    · rw [small_count n small good]
      have pos : 0 < 2^(n/4) := Nat.pow_pos (by decide)
      split <;> simp only [Nat.mul_zero,Nat.mul_one] <;> omega
    · have hc : 1 - ((n%4 : Nat):Int) = 0 ∨ 1 - ((n%4 : Nat):Int) = 1 := by omega
      rw [total, if_pos good, factor]
      exact iff_of_true (Nat.mul_pos (Nat.pow_pos (by decide)) (positive hc (by omega)))
        (by omega)
  · rw [total_off n (by omega)]
    omega

theorem board_exists_iff (n : Nat) :
    (∃ Q, BoardN n Q) ↔ (n%4 = 0 ∨ n%4 = 1) ∧ n ≠ 8 ∧ n ≠ 9 := by
  rw [← total_pos_iff]
  obtain ⟨qs,_,spec,len⟩ := (countsN_iff n _).mpr rfl
  rw [← len]
  constructor
  · rintro ⟨Q,h⟩
    exact List.length_pos_of_mem ((spec Q).mpr h)
  · intro pos
    exact ⟨qs[0],(spec _).mp (List.getElem_mem pos)⟩

#print axioms initial_counts
#print axioms total_pos_iff
#print axioms board_exists_iff
end QueensGrowth
