import LadderBox.Polynomial

/-!
# Ordered coordinates in the ladder box

Indices `0, …, n-1` denote sites `1, …, n`. A gap is tagged by
`false` for α and `true` for β. Positions are reconstructed by summing
outward gaps from zero on the appropriate half-axis.
-/

namespace LadderBox.OrderedGaps

open Finset

abbrev Gap (n : ℕ) := Bool × Fin n

variable {n : ℕ}

def posPath (b : Bool) (k : ℕ) (i : Fin n) : Finset (Gap n) :=
  univ.filter fun a => a.1 = b ∧ k ≤ a.2.val ∧ a.2 ≤ i

def negPath (b : Bool) (k : ℕ) (i : Fin n) : Finset (Gap n) :=
  univ.filter fun a => a.1 = b ∧ a.2.val < k ∧ i ≤ a.2

/-- Gaps in the exponent difference `αᵢ⁺ - αⱼ`, or its β counterpart. -/
def diffPath (b : Bool) (k : ℕ) (i j : Fin n) : Finset (Gap n) :=
  (posPath b k i \ posPath b k j) ∪ negPath b k j

variable (b : Bool) (k : ℕ) {i j : Fin n}

@[simp] theorem mem_posPath {a : Gap n} :
    a ∈ posPath b k i ↔ a.1 = b ∧ k ≤ a.2.val ∧ a.2 ≤ i := by
  simp [posPath]

@[simp] theorem mem_negPath {a : Gap n} :
    a ∈ negPath b k i ↔ a.1 = b ∧ a.2.val < k ∧ i ≤ a.2 := by
  simp [negPath]

theorem posPath_empty : posPath b k i = ∅ ↔ i.val < k :=
  ⟨fun h => lt_of_not_ge fun hi => (nonempty_iff_ne_empty.mp
      ⟨(b, i), (mem_posPath b k).mpr ⟨rfl, hi, le_rfl⟩⟩) h,
   fun hi => eq_empty_iff_forall_notMem.mpr fun _ ha => by
      have h := (mem_posPath b k).mp ha
      exact (not_le.mpr hi) (h.2.1.trans h.2.2)⟩

theorem negPath_empty : negPath b k i = ∅ ↔ k ≤ i.val :=
  ⟨fun h => le_of_not_gt fun hi => (nonempty_iff_ne_empty.mp
      ⟨(b, i), (mem_negPath b k).mpr ⟨rfl, hi, le_rfl⟩⟩) h,
   fun hi => eq_empty_iff_forall_notMem.mpr fun _ ha => by
      have h := (mem_negPath b k).mp ha
      exact (not_lt.mpr (hi.trans h.2.2)) h.2.1⟩

theorem diffPath_empty (hji : j ≤ i) :
    diffPath b k i j = ∅ ↔ j = i ∧ k ≤ i.val :=
  ⟨fun h =>
    have he := union_eq_empty.mp h
    have hj := (negPath_empty b k).mp he.2
    have hi : k ≤ i.val := hj.trans hji
    have hm := (sdiff_eq_empty_iff_subset.mp he.1)
      ((mem_posPath b k (a := (b, i))).mpr ⟨rfl, hi, le_rfl⟩)
    ⟨le_antisymm hji ((mem_posPath b k).mp hm).2.2, hi⟩,
   fun h => by simp [diffPath, h.1, (negPath_empty b k).mpr h.2]⟩

noncomputable def position (g : Gap n → ℝ) (b : Bool) (k : ℕ) (i : Fin n) : ℝ :=
  ∑ a ∈ posPath b k i, g a - ∑ a ∈ negPath b k i, g a

variable {g : Gap n → ℝ} (hg : ∀ a, 0 ≤ g a)

include hg in
theorem posPath_sum (i : Fin n) :
    ∑ a ∈ posPath b k i, g a = max (position g b k i) 0 :=
  if hi : i.val < k then by
    simp only [position, (posPath_empty b k).mpr hi, sum_empty, zero_sub,
      max_eq_right (neg_nonpos.mpr (sum_nonneg fun a _ => hg a))]
  else by
    simp only [position, (negPath_empty b k).mpr (le_of_not_gt hi), sum_empty,
      sub_zero, max_eq_left (sum_nonneg fun a _ => hg a)]

include hg in
theorem diffPath_sum (hji : j ≤ i) :
    ∑ a ∈ diffPath b k i j, g a = max (position g b k i) 0 - position g b k j :=
  have hsub : posPath b k j ⊆ posPath b k i := fun _ ha =>
    let h := (mem_posPath b k).mp ha
    (mem_posPath b k).mpr ⟨h.1, h.2.1, h.2.2.trans hji⟩
  have hd : Disjoint (posPath b k i \ posPath b k j) (negPath b k j) :=
    disjoint_left.mpr fun _ ha hb =>
      (not_lt.mpr ((mem_posPath b k).mp (mem_sdiff.mp ha).1).2.1)
        ((mem_negPath b k).mp hb).2.1
  by rw [diffPath, sum_union hd, sum_sdiff_eq_sub hsub, ← posPath_sum b k hg i,
    position, sub_sub_eq_add_sub, sub_add_eq_add_sub]

noncomputable def gapValue (g : Gap n → ℝ) (q : ℝ) (a : Gap n) : ℝ :=
  Real.exp (-g a / q)

include hg in
theorem gapValue_mem {q : ℝ} (hq : 0 ≤ q) (a : Gap n) :
    0 ≤ gapValue g q a ∧ gapValue g q a ≤ 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hg _)) hq)⟩

theorem monomial_full (g : Gap n → ℝ) (q : ℝ) (D : Finset (Gap n)) :
    gapMonomial (gapValue g q) univ D = Real.exp (-(∑ a ∈ D, g a) / q) := by
  simp [gapMonomial, gapValue, ← Real.exp_sum, div_eq_mul_inv, ← sum_mul]

end LadderBox.OrderedGaps
