import LadderBox.GapGeometry

/-!
# Positivity of gaps and the ordered sign sectors
-/

namespace LadderBox.OrderedGaps

open Finset

variable {n : ℕ} {g : Gap n → ℝ} (hg : ∀ a, 0 < g a)
    (b : Bool) (k : ℕ) {i j : Fin n}

include hg in
theorem position_neg (hi : i.val < k) : position g b k i < 0 :=
  have hs : 0 < ∑ a ∈ negPath b k i, g a :=
    sum_pos (fun a _ => hg a) ⟨(b, i), (mem_negPath b k).mpr ⟨rfl, hi, le_rfl⟩⟩
  by simpa [position, (posPath_empty b k).mpr hi] using hs

include hg in
theorem position_pos (hi : k ≤ i.val) : 0 < position g b k i :=
  have hs : 0 < ∑ a ∈ posPath b k i, g a :=
    sum_pos (fun a _ => hg a) ⟨(b, i), (mem_posPath b k).mpr ⟨rfl, hi, le_rfl⟩⟩
  by simpa [position, (negPath_empty b k).mpr hi] using hs

include hg in
theorem position_neg_iff : position g b k i < 0 ↔ i.val < k :=
  ⟨fun h => lt_of_not_ge fun hi => (position_pos hg b k hi).not_ge h.le,
   position_neg hg b k⟩

include hg in
theorem position_strictMono : StrictMono (position g b k) := fun i j hij =>
  have hp : posPath b k i ⊆ posPath b k j := fun _ ha =>
    let h := (mem_posPath b k).mp ha
    (mem_posPath b k).mpr ⟨h.1, h.2.1, h.2.2.trans hij.le⟩
  have hm : negPath b k j ⊆ negPath b k i := fun _ ha =>
    let h := (mem_negPath b k).mp ha
    (mem_negPath b k).mpr ⟨h.1, h.2.1, hij.le.trans h.2.2⟩
  if hj : j.val < k then
    have h : ∑ a ∈ negPath b k j, g a < ∑ a ∈ negPath b k i, g a :=
      sum_lt_sum_of_subset hm ((mem_negPath b k (a := (b,i))).mpr
        ⟨rfl, lt_trans hij hj, le_rfl⟩)
        (fun ha => hij.not_ge ((mem_negPath b k).mp ha).2.2) (hg _) (fun a _ _ => (hg a).le)
    have h' : ∑ a ∈ posPath b k i, g a ≤ ∑ a ∈ posPath b k j, g a :=
      sum_le_sum_of_subset_of_nonneg hp (fun a _ _ => (hg a).le)
    by simpa only [position, sub_eq_add_neg] using add_lt_add_of_le_of_lt h' (neg_lt_neg h)
  else
    have h : ∑ a ∈ posPath b k i, g a < ∑ a ∈ posPath b k j, g a :=
      sum_lt_sum_of_subset hp ((mem_posPath b k (a := (b,j))).mpr
        ⟨rfl, le_of_not_gt hj, le_rfl⟩)
        (fun ha => hij.not_ge ((mem_posPath b k).mp ha).2.2) (hg _) (fun a _ _ => (hg a).le)
    have h' : ∑ a ∈ negPath b k j, g a ≤ ∑ a ∈ negPath b k i, g a :=
      sum_le_sum_of_subset_of_nonneg hm (fun a _ _ => (hg a).le)
    by simpa only [position, sub_eq_add_neg] using add_lt_add_of_lt_of_le h (neg_le_neg h')

/-- First site to the right of zero. -/
theorem position_first_pos (g : Gap n → ℝ) (hi : i.val = k) :
    position g b k i = g (b, i) :=
  have hp : posPath b k i = {(b, i)} := by
    ext ⟨u, a⟩
    by_cases hu : u = b <;> simp [hu]
    omega
  by simp [position, hp, (negPath_empty b k).mpr hi.ge]

/-- First site to the left of zero. -/
theorem position_first_neg (g : Gap n → ℝ) (hi : i.val + 1 = k) :
    position g b k i = -g (b, i) :=
  have hm : negPath b k i = {(b, i)} := by
    ext ⟨u, a⟩
    by_cases hu : u = b <;> simp [hu]
    omega
  by simp [position, hm, (posPath_empty b k).mpr (show i.val < k by omega)]

/-- Adjacent positive sites are separated by the outer site's gap. -/
theorem position_adjacent_pos (g : Gap n → ℝ) (hij : i.val + 1 = j.val) (hi : k ≤ i.val) :
    position g b k j - position g b k i = g (b, j) :=
  have hp : posPath b k j = insert (b, j) (posPath b k i) := by
    ext ⟨u, a⟩
    by_cases hu : u = b <;> simp [hu]
    omega
  have hn : (b,j) ∉ posPath b k i := fun h =>
    (show i < j by omega).not_ge ((mem_posPath b k).mp h).2.2
  by simp [position, hp, sum_insert hn, (negPath_empty b k).mpr hi,
    (negPath_empty b k).mpr (show k ≤ j.val by omega)]

/-- Adjacent negative sites are separated by the outer site's gap. -/
theorem position_adjacent_neg (g : Gap n → ℝ) (hij : i.val + 1 = j.val) (hj : j.val < k) :
    position g b k j - position g b k i = g (b, i) :=
  have hm : negPath b k i = insert (b, i) (negPath b k j) := by
    ext ⟨u, a⟩
    by_cases hu : u = b <;> simp [hu]
    omega
  have hn : (b,i) ∉ negPath b k j := fun h =>
    (show i < j by omega).not_ge ((mem_negPath b k).mp h).2.2
  by simp [position, hm, sum_insert hn, (posPath_empty b k).mpr hj,
    (posPath_empty b k).mpr (show i.val < k by omega)]

end LadderBox.OrderedGaps
