module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Multiset.Lattice
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Squares and maxima of integer partitions
-/

@[expose] public section
namespace MirrorPeriods.Triangles

open Multiset

def squares (L : Multiset ℕ) : ℤ := (L.map (fun x : ℕ => (x:ℤ)^2)).sum

def largest (L : Multiset ℕ) : ℕ := L.sup


variable {L : Multiset ℕ} {a b x : ℕ}

@[simp] theorem squares_zero : squares 0 = 0 := by
  simp [squares]

@[simp] theorem squares_cons (i : ℕ) (s : Multiset ℕ) :
    squares (i ::ₘ s) = (i:ℤ)^2 + squares s := by
  simp [squares]

@[simp] theorem largest_zero : largest 0 = 0 := by
  simp [largest]

@[simp] theorem largest_cons (i : ℕ) (s : Multiset ℕ) :
    largest (i ::ₘ s) = max i (largest s) := by
  exact Multiset.sup_cons i s

theorem largest_le : largest L ≤ a ↔ ∀ i ∈ L, i ≤ a := by
  exact Multiset.sup_le

theorem le_largest (h : x ∈ L) : x ≤ largest L := by
  exact largest_le.mp (le_refl _) _ h

theorem largest_le_sum (L : Multiset ℕ) : largest L ≤ L.sum := by
  exact largest_le.mpr fun _ hi => Multiset.le_sum_of_mem hi

theorem largest_mem (h : 0 < L.sum) : largest L ∈ L := by
  induction L using Multiset.induction_on with
  | empty => simp at h
  | cons i s ih =>
    rw [largest_cons, mem_cons]
    rcases le_or_gt (largest s) i with hl | hg
    · exact Or.inl (max_eq_left hl)
    · right
      rw [max_eq_right hg.le]
      exact ih (lt_of_lt_of_le (lt_of_le_of_lt (Nat.zero_le _) hg) (largest_le_sum _))

theorem squares_bounded (h : largest L ≤ x) : squares L ≤ (L.sum:ℤ) * x := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    rw [largest_cons, max_le_iff] at h
    rw [squares_cons, sum_cons, Nat.cast_add, add_mul]
    refine add_le_add ?_ (ih h.2)
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h.1) (by omega)

theorem squares_le (L : Multiset ℕ) : squares L ≤ (L.sum:ℤ)^2 := by
  rw [sq]
  exact squares_bounded (largest_le_sum L)

def Positive (L : Multiset ℕ) := ∀ i ∈ L, 0 < i

theorem Positive.tail (h : Positive (x ::ₘ L)) : Positive L := by
  exact fun i hi => h i (mem_cons_of_mem hi)

theorem Positive.sum_pos (h : Positive L) (hne : L ≠ 0) : 0 < L.sum := by
  obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero hne
  exact (h i hi).trans_le (le_sum_of_mem hi)

theorem Positive.squares_gap (h : Positive L) :
    L = {L.sum} ∨ squares L ≤ (L.sum:ℤ)^2 - 2*((L.sum:ℤ)-1) := by
  by_cases h0 : L = 0
  · simp [h0]
  obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero h0
  obtain ⟨s,rfl⟩ := exists_cons_of_mem hi
  by_cases hs : s = 0
  · simp [hs]
  have hp := h.tail.sum_pos hs
  have hq := h i hi
  right
  rw [squares_cons, sum_cons, Nat.cast_add]
  nlinarith only [squares_le s, mul_nonneg (show 0 ≤ (i:ℤ)-1 by omega)
    (show 0 ≤ (s.sum:ℤ)-1 by omega)]

theorem split_largest (p : a.Partition) (ha : 0 < a) :
    ∃ s : Multiset ℕ, p.parts = largest p.parts ::ₘ s ∧ Positive s ∧
      (s.sum:ℤ) = a - (largest p.parts:ℤ) := by
  obtain ⟨s,hs⟩ := exists_cons_of_mem (largest_mem (show 0 < p.parts.sum by rwa [p.parts_sum]))
  refine ⟨s,hs,?_,?_⟩
  · have h : Positive p.parts := fun _ hi => p.parts_pos hi
    rw [hs] at h
    exact h.tail
  have h := p.parts_sum
  rw [hs, sum_cons] at h
  omega

theorem top_le (p : a.Partition) : largest p.parts ≤ a := by
  exact (largest_le_sum _).trans_eq p.parts_sum

theorem top_eq (p : a.Partition) (ha : 0 < a) (h : largest p.parts = a) :
    p.parts = {a} := by
  obtain ⟨s,hs,hp,hv⟩ := split_largest p ha
  have hz : s = 0 := by_contra fun hh => (show ¬0 < s.sum by omega) (hp.sum_pos hh)
  exact hs.trans (by rw [h,hz]; rfl)

theorem cap_square (p : a.Partition) {c : ℕ} (h : largest p.parts ≤ c) :
    squares p.parts ≤ (a:ℤ) * c := by
  simpa only [p.parts_sum] using squares_bounded h

theorem split_square (p : a.Partition) (ha : 0 < a) :
    squares p.parts ≤ (largest p.parts:ℤ)^2 + (a - (largest p.parts:ℤ))^2 := by
  obtain ⟨s,hs,_,hv⟩ := split_largest p ha
  rw [← hv]
  exact (congrArg squares hs).trans_le (by rw [squares_cons]; exact add_le_add le_rfl (squares_le s))

def twoParts (p : a.Partition) : Prop :=
  p.parts = largest p.parts ::ₘ {a - largest p.parts}

theorem split_gap (p : a.Partition) (ha : 0 < a) (h : ¬twoParts p) :
    squares p.parts ≤ (largest p.parts:ℤ)^2 + (a-(largest p.parts:ℤ))^2 -
      2*(a-(largest p.parts:ℤ)-1) := by
  obtain ⟨s,hs,hp,hv⟩ := split_largest p ha
  rcases hp.squares_gap with he|he
  · have he' : s.sum = a - largest p.parts := by omega
    rw [he'] at he
    exact False.elim (h (hs.trans (by rw [he])))
  rw [← hv, add_sub_assoc]
  exact (congrArg squares hs).trans_le (by rw [squares_cons]; exact add_le_add le_rfl he)

theorem twoParts.size (p : a.Partition) (h : twoParts p) : a ≤ 2 * largest p.parts := by
  have hi : a - largest p.parts ∈ p.parts :=
    (congrArg (fun L => a - largest p.parts ∈ L) h).mpr (by simp)
  have := le_largest hi
  omega

theorem twoParts.squares (p : a.Partition) (h : twoParts p) :
    Triangles.squares p.parts = (largest p.parts:ℤ)^2 + (a-(largest p.parts:ℤ))^2 := by
  refine (congrArg Triangles.squares h).trans ?_
  simp [Triangles.squares, Nat.cast_sub (top_le p)]

/-- Definition 1.30 in Gräfnitz, arXiv:2503.18661v1. -/
structure Admissible (p : a.Partition) (q : b.Partition) : Prop where
  energy : squares p.parts + squares q.parts = (a:ℤ) * b + 1
  first : largest p.parts ≤ b
  second : largest q.parts ≤ a
  joint : largest p.parts + largest q.parts ≤ max a b

abbrev Pairs (a b : ℕ) := { z : a.Partition × b.Partition // Admissible z.1 z.2 }

abbrev Full (a b : ℕ) := { z : Pairs a b // z.val.1.parts = {a} }

noncomputable def count (a b : ℕ) : ℕ := by
  classical
  exact Fintype.card (Pairs a b)

noncomputable def fullCount (a b : ℕ) : ℕ := by
  classical
  exact Fintype.card (Full a b)

@[simp] theorem largest_singleton (m : ℕ) : largest {m} = m := by
  simp [largest]

@[simp] theorem squares_singleton (m : ℕ) : squares {m} = (m:ℤ)^2 := by
  simp [squares]

theorem Admissible.swap {p : a.Partition} {q : b.Partition} (h : Admissible p q) :
    Admissible q p := by
  refine ⟨?_, h.second,h.first,?_⟩
  · rw [add_comm, h.energy, mul_comm]
  simpa only [add_comm, max_comm] using h.joint

end MirrorPeriods.Triangles
