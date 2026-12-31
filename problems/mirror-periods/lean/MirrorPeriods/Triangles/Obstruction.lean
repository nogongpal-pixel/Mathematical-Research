module

public import MirrorPeriods.Triangles.Sharp
public import MirrorPeriods.Triangles.Jets

/-!
# Unrealizable admissible pairs of coprime sizes
-/

@[expose] public section
namespace MirrorPeriods.Triangles

open Multiset Polynomial

variable {K : Type*} [CommRing K] {a b t : ℕ}

def needs (L : Multiset ℕ) (i : ℕ) : ℕ := (L.map (fun j => j-i)).sum

/-- A coefficient grid on the right triangle with intercepts b and a.
Only the corner at the origin is required to be nonzero. -/
structure Layers (p : a.Partition) (q : b.Partition) (R S : ℕ → K[X]) : Prop where
  link : ∀ i j, (S j).coeff i = (R i).coeff j
  corner : (R 0).coeff 0 ≠ 0
  support : ∀ i j, (R i).coeff j ≠ 0 → i*b + j*a ≤ a*b
  row : ∀ i, (X+1)^needs q.parts i ∣ R i
  col : ∀ j, (X+1)^needs p.parts j ∣ S j

def leftBad : Nat.Partition 4 where
  parts := 3 ::ₘ {1}
  parts_sum := by decide
  parts_pos := by
    intro i hi
    simp at hi
    omega

def rightBad (t : ℕ) : Nat.Partition (4*t+5) where
  parts := 3 ::ₘ 1 ::ₘ 1 ::ₘ replicate t 4
  parts_sum := by
    simp only [sum_cons,sum_replicate,smul_eq_mul]
    omega
  parts_pos := by
    intro i hi
    simp only [mem_cons,mem_replicate] at hi
    omega


theorem bad_pair (ht : 0 < t) : Admissible leftBad (rightBad t) := by
  have h : largest (replicate t 4) ≤ 4 := largest_le.mpr fun _ hi => (mem_replicate.mp hi).2.le
  constructor
  · simp [squares,leftBad,rightBad]
    ring
  all_goals simp only [rightBad,leftBad,largest_cons, largest_singleton]
  all_goals omega

theorem bad_needs (t : ℕ) :
    needs (rightBad t).parts 0 = 4*t+5 ∧
    needs (rightBad t).parts 1 = 3*t+2 ∧
    needs (rightBad t).parts 2 = 2*t+1 ∧
    needs (rightBad t).parts 3 = t := by
  simp [needs,rightBad,smul_eq_mul]
  omega

variable {R S : ℕ → K[X]}

theorem rows (h : Layers leftBad (rightBad t) R S) :
    (R 0).natDegree ≤ 4*t+5 ∧ (R 1).natDegree ≤ 3*t+2+1 ∧
    (R 2).natDegree ≤ 2*t+1+1 ∧ (R 3).natDegree ≤ t+1 := by
  simp only [natDegree_le_iff_coeff_eq_zero]
  refine ⟨?_,?_,?_,?_⟩ <;> intro j hj <;> by_contra hn
  · have := h.support 0 j hn
    omega
  · have := h.support 1 j hn
    omega
  · have := h.support 2 j hn
    omega
  have := h.support 3 j hn
  omega

theorem cols (h : Layers leftBad (rightBad t) R S) (j : ℕ) :
    (S j).natDegree ≤ 4 ∧ (0 < j → (S j).natDegree ≤ 3) := by
  have hl (i : ℕ) (hi : (S j).coeff i ≠ 0) : i ≤ 4 ∧ (0 < j → i ≤ 3) := by
    rw [h.link] at hi
    have hf := h.support i j hi
    have hg : i ≤ 4 := Nat.le_of_mul_le_mul_right (le_trans (Nat.le_add_right _ _) hf) (by omega)
    refine ⟨hg,fun hj => ?_⟩
    by_contra! hn
    rw [show i = 4 by omega] at hf
    omega
  simp only [natDegree_le_iff_coeff_eq_zero]
  constructor
  · exact fun i hi => by_contra fun hn => hi.not_ge (hl i hn).1
  exact fun hj i hi => by_contra fun hn => hi.not_ge ((hl i hn).2 hj)

theorem impossible [IsDomain K] (R S : ℕ → K[X]) :
    ¬ Layers leftBad (rightBad t) R S := by
  intro h
  obtain ⟨n₀,n₁,n₂,n₃⟩ := rows h
  obtain ⟨r₀,r₁,r₂,r₃⟩ := bad_needs t
  apply h.corner
  refine no_corner t R S h.link ?_ n₀ ?_ n₁ ?_ n₂ ?_ n₃ ?_ (cols h 0).1 ?_
    ((cols h 1).2 (by decide)) ?_ ((cols h 2).2 (by decide))
  · exact r₀ ▸ h.row 0
  · exact r₁ ▸ h.row 1
  · exact r₂ ▸ h.row 2
  · exact r₃ ▸ h.row 3
  · exact h.col 0
  · exact h.col 1
  exact h.col 2

/-- Counterexamples to the layer-realization assertion of Gräfnitz 1.32.
The obstruction uses only two edges, and holds over every integral domain. -/
theorem nonrealizable (K : Type*) [CommRing K] [IsDomain K] (ht : 0 < t) :
    Nat.Coprime 4 (4*t+5) ∧ ∃ z : Pairs 4 (4*t+5),
      ∀ R S : ℕ → K[X], ¬ Layers z.val.1 z.val.2 R S := by
  rw [Nat.coprime_mul_left_add_right]
  exact ⟨by decide,⟨⟨_,_⟩,bad_pair ht⟩,impossible⟩

end MirrorPeriods.Triangles
