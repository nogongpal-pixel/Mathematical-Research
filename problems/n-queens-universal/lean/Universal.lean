import Bridge
import Matching

/-!
# Quarter-turn symmetric N-queens solutions by central insertion

Jeongmu Ryu

This file proves existence of a successful insertion at every order 4k
with k ≥ 4, and the existence assertion in Hexagon 2612.08091v1, 18(1).
The accompanying paper and Lean formalization were prepared with OpenAI Codex.
-/
namespace Queens

/-- A quarter-turn invariant solution on the 4k board that is still
    a solution after inserting the central row, column and queen. -/
theorem insertion_exists (k : Nat) (hk : 4 ≤ k) :
    ∃ qs, Solution (4*(k:Int)) qs ∧
      Solution (4*(k:Int)+1) (enlarge (2*(k:Int)) qs) :=
  (universal_matching k hk).elim fun ps ⟨len, all, pair⟩ =>
    matching_solution ps len (fun p hp => (all p hp).1) pair

/-- Existence part of the Ahrens question in Hexagon 2612.08091v1,
    Problem 18(1). Orders 12 and 13 use separate examples. -/
theorem ahrens (n : Nat) (hn : 12 ≤ n) (hav : n%4 = 0 ∨ n%4 = 1) :
    ∃ qs, Solution (n:Int) qs := by
  by_cases big : 16 ≤ n
  · exact (insertion_exists (n/4) (by omega)).elim fun qs ⟨hev, hod⟩ =>
      hav.elim (fun he => ⟨qs, (show 4*((n/4:Nat):Int) = (n:Int) by omega) ▸ hev⟩)
        (fun ho => ⟨enlarge (2*((n/4:Nat):Int)) qs,
          (show 4*((n/4:Nat):Int)+1 = (n:Int) by omega) ▸ hod⟩)
  · exact hav.elim (fun he => ⟨board12, (show (12:Int) = (n:Int) by omega) ▸ valid12⟩)
      (fun ho => ⟨board13, (show (13:Int) = (n:Int) by omega) ▸ valid13⟩)

#check insertion_exists
#print axioms insertion_exists
#check ahrens
#print axioms ahrens

end Queens
