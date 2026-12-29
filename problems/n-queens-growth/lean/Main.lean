import Examples
import Fifth
import LogLeading
import Transfer
import GridWitness
import GridNumeric
import GridPrecision
import FieldConversion
import AzumaMarginal

/-!
# Quarter-turn invariant n-queens

Both normalized root limits are unconditional and use the same grid cut.
Identification with the ordinary queens growth is a separate implication.
-/
namespace QueensGrowth
open QueensGeometry

theorem count_exact (n a : Nat) (h : CountsN n a) :
    (0 < a ↔ (n%4 = 0 ∨ n%4 = 1) ∧ n ≠ 8 ∧ n ≠ 9) ∧
    (n%4 ≤ 1 → a = 2^(n/4) * B (n/4) (1 - ((n%4 : Nat):Int))) := by
  rw [(countsN_iff n a).mp h]
  refine ⟨total_pos_iff n, fun good => ?_⟩
  rw [total, if_pos good, factor]

/-- A joint bound on all sufficiently large admissible orders, for any
duplicate-free exhaustive enumeration of quarter-turn invariant boards. -/
theorem eventual_count :
    ∃ n₀ : Nat, ∀ n ≥ n₀, n%4 ≤ 1 → ∀ a, CountsN n a →
      let k := n/4
      2^k ≤ a ∧ 5^k * a ≤ n^k ∧ 10^k * (a / 2^k) ≤ n^k := by
  obtain ⟨N,hN⟩ := QueensUpper.fifth (c := 0) (Or.inl rfl)
  obtain ⟨M,hM⟩ := QueensUpper.fifth (c := 1) (Or.inr rfl)
  refine ⟨4*(N + M + 4), ?_⟩
  intro n hn good a ha
  obtain ⟨pos,eq⟩ := count_exact _ _ ha
  have p := pos.mpr (by omega)
  have lower : 2^(n/4) ≤ a := by
    have e := eq good
    rw [e] at p ⊢
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left p)
  refine ⟨lower, ?_⟩
  rw [(countsN_iff n a).mp ha]
  rcases (show n%4 = 0 ∨ n%4 = 1 by omega) with h|h
  · have e : orderNat (n/4) 1 = n := by unfold orderNat; omega
    simpa only [e] using hM (n/4) (by omega)
  · have e : orderNat (n/4) 0 = n := by unfold orderNat; omega
    simpa only [e] using hN (n/4) (by omega)

/-- Unconditional joint numerical bound for both admissible residues. -/
theorem numerical_count :
    ∃ n₀ : Nat, ∀ n ≥ n₀, n%4 ≤ 1 → ∀ a, CountsN n a →
      let k := n/4
      2^k ≤ a ∧ 1250^k * a ≤ (249*n)^k ∧ 2500^k * (a / 2^k) ≤ (249*n)^k := by
  obtain ⟨N,hN⟩ := QueensGrid.numeric_upper (c := 0) (Or.inl rfl)
  obtain ⟨M,hM⟩ := QueensGrid.numeric_upper (c := 1) (Or.inr rfl)
  obtain ⟨K,hK⟩ := eventual_count
  refine ⟨K+4*(N+M),?_⟩
  intro n hn good a ha
  refine ⟨(hK n (by omega) good a ha).1,?_⟩
  rw [(countsN_iff n a).mp ha]
  rcases (show n%4 = 0 ∨ n%4 = 1 by omega) with h|h
  · have e : orderNat (n/4) 1 = n := by unfold orderNat; omega
    simpa only [e] using hM (n/4) (by omega)
  · have e : orderNat (n/4) 0 = n := by unfold orderNat; omega
    simpa only [e] using hN (n/4) (by omega)

open QueensGrid

/-- These are tests of the variational quantity alone. -/
theorem grid_bracket : Below 13 100 ∧ Above 249 1250 :=
  ⟨uniform_below,numeric_above⟩

/-- The two labelled sequences on both admissible residues, to
arbitrarily fine rational precision. The interval has width 2/b
for the first normalized root and 1/b for the second. -/
theorem quarter_turn_growth (p : Nat) :
    ∃ i b, 0<i ∧ 2*p < b ∧ Below i b ∧ Above (i+2) b ∧
      ∃ N, ∀ n ≥ N, n%4 ≤ 1 → ∀ a, CountsN n a →
        let k := n/4
        (i*n)^k ≤ b^k*a ∧ b^k*a ≤ ((i+2)*n)^k ∧
        (i*n)^k ≤ (2*b)^k*(a/2^k) ∧ (2*b)^k*(a/2^k) ≤ ((i+2)*n)^k := by
  obtain ⟨i,b,hi,hb,low,high⟩ := grid_precision p
  exact ⟨i,b,hi,hb,low,high,grid_interval low high⟩

/-- Explicit bounds on both counts, including exponential lower bounds. -/
theorem numerical_interval :
    ∃ N, ∀ n ≥ N, n%4 ≤ 1 → ∀ a, CountsN n a →
      let k := n/4
      (13*n)^k ≤ 100^k*a ∧ 1250^k*a ≤ (249*n)^k ∧
      (13*n)^k ≤ 200^k*(a/2^k) ∧ 2500^k*(a/2^k) ≤ (249*n)^k :=
  grid_interval grid_bracket.1 grid_bracket.2

/-- Only the comparison to unrestricted boards needs their root law. -/
theorem grid_comparison {c : Int} (hc : c=0 ∨ c=1)
    (ord : OrdinaryRoots Below Above) :
    SameRate (fun k => total (orderNat k c) ^ 4) (fun k => Q (orderNat k c)) :=
  QueensV.rate_of_approximation hc (QueensFold.approximation hc) ord

#check QueensFold.approximation
#check QueensV.vertex_theorem
#check quarter_turn_growth
#check numerical_interval
#print axioms QueensFold.approximation
#print axioms QueensV.vertex_theorem
#print axioms quarter_turn_growth
#print axioms numerical_interval
#check numerical_count
#check grid_bracket
#check QueensGrid.actual_upper
#check grid_limits
#check grid_comparison
#print axioms numerical_count
#print axioms grid_bracket
#print axioms QueensGrid.actual_upper
#print axioms grid_limits
#print axioms grid_comparison
#check count_exact
#check eventual_count
#check QueensBlocks.leading_quarter
#check conditional_growth
#print axioms count_exact
#print axioms eventual_count
#print axioms QueensBlocks.leading_quarter
#print axioms conditional_growth
end QueensGrowth
