import Comb

noncomputable section
open Finset
namespace Hook

def pool (M : ℕ) (S : Finset ℕ) (n : ℕ) : Finset (Multiset ℕ) :=
  (range (n+1)).biUnion fun j => parts M S j

theorem mem_pool {M : ℕ} {S : Finset ℕ} {n : ℕ} {x : Multiset ℕ} :
    x ∈ pool M S n ↔ x.sum ≤ n ∧ ∀ j ∈ x, allowed M S j := by
  simp only [pool, mem_biUnion, mem_parts, mem_range]
  constructor
  · rintro ⟨j,hj,e,h⟩
    exact ⟨by omega,h⟩
  · rintro ⟨h,hx⟩
    exact ⟨x.sum,by omega,rfl,hx⟩

theorem pool_card (M : ℕ) (S : Finset ℕ) (n : ℕ) :
    ((pool M S n).card : ℝ) = partSum (pCount M S) n := by
  unfold pool
  rw [card_biUnion]
  · simp [partSum, pCount]
  · intro i hi j hj hij
    apply disjoint_left.mpr
    intro x h g
    have := (mem_parts.mp h).1
    have := (mem_parts.mp g).1
    omega

end Hook
