module

public import MirrorPeriods.IndexExtra.Irreducible
public import Mathlib.RingTheory.Ideal.Height

/-!
# Coordinate strata and codimension on the cone
-/

@[expose] public section
namespace MirrorPeriods.Index

open Ideal Finset

variable {n : ℕ} {i j : Coord n}

theorem variable_height (hn : 2 ≤ n) (i : Coord n) :
    1 ≤ (span {variableClass i}).height := by
  apply one_le_height_span_singleton_of_mem_nonZeroDivisors
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  apply variable_regular hn i
  change variableClass i * x = variableClass i * 0
  rw [mul_comm,hx,mul_zero]

theorem pair_height (hn : 2 ≤ n) (hij : i ≠ j)
    (P : Ideal (ConeRing n)) [P.IsPrime] (hi : variableClass i ∈ P)
    (hj : variableClass j ∈ P) : 2 ≤ P.height := by
  obtain ⟨Q,hQ,hQP⟩ := exists_minimalPrimes_le ((span_singleton_le_iff_mem P).mpr hi)
  have := hQ.isPrime
  have hne : variableClass j ∉ Q := by
    intro hh
    obtain ⟨u,hu,hv⟩ := exists_mul_mem_of_mem_minimalPrimes hQ hh
    exact hu (mem_span_singleton.mpr (cancel_pair hn hij (mem_span_singleton.mp hv)))
  have hlt : Q < P := lt_of_le_of_ne hQP fun h => hne (h.symm ▸ hj)
  have h1 : 1 ≤ Q.height := (variable_height hn i).trans (height_mono hQ.1.2)
  exact (show 2 ≤ Q.height + 1 by simpa only [one_add_one_eq_two] using add_le_add_left h1 1).trans
    (height_add_one_le_of_lt_of_isPrime hlt)

theorem chart_mem_prime (P : Ideal (ConeRing n)) [P.IsPrime] (i : Coord n) :
    chartProduct i ∈ P ↔ ∃ j, j ≠ i ∧ variableClass j ∈ P := by
  simp only [chartProduct,IsPrime.prod_mem_iff,mem_erase,mem_univ,and_true]

/-- Every prime outside all the principal charts has height at least two.
The open set therefore contains all codimension-one points. -/
theorem complement_height (hn : 2 ≤ n) (P : Ideal (ConeRing n)) [P.IsPrime]
    (h : ∀ i, chartProduct i ∈ P) : 2 ≤ P.height := by
  obtain ⟨i,_,hi⟩ := (chart_mem_prime P _).mp (h (.inr (firstSlot n)))
  obtain ⟨j,hj,hj'⟩ := (chart_mem_prime P _).mp (h i)
  exact pair_height hn hj P hj' hi

theorem chart_at_height_one (hn : 2 ≤ n) (P : Ideal (ConeRing n)) [P.IsPrime]
    (h : P.height ≤ 1) : ∃ i, chartProduct i ∉ P := by
  by_contra! h'
  exact (by decide : ¬(2:ℕ∞) ≤ 1) ((complement_height hn P h').trans h)

end MirrorPeriods.Index
