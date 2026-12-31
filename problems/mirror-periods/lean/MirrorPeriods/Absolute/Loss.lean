module

public import MirrorPeriods.Polytope
public import MirrorPeriods.Absolute.Relative

/-!
# A negative row total is excluded by separation
-/

@[expose] public section
noncomputable section
open Finset
open scoped Pointwise
namespace MirrorPeriods.Rows


open MirrorPeriods.Lattice Variables

variable {α β ι : Type} {m : α → ℤ} {v : α → ι → ℤ} {j : α}

theorem embed_zsmul (k : ℤ) (z : ι → ℤ) : embed (k • z) = (k : ℝ) • embed z := by
  ext i
  simp [embed]

theorem embed_sum (s : Finset α) (f : α → ι → ℤ) :
    embed (∑ i ∈ s, f i) = ∑ i ∈ s, embed (f i) := by
  ext i
  simp [embed,Finset.sum_apply]

theorem diluted_sum {D : Set (ι → ℝ)} (hc : Convex ℝ D) (hz : 0 ∈ D)
    (s : Finset α) {d : ℤ} (hv : ∀ x ∈ s, embed (v x) ∈ D)
    (hm : ∀ x ∈ s, 0 ≤ m x) (hd : ∑ x ∈ s, m x ≤ d) :
    embed (∑ x ∈ s, m x • v x) ∈ (d:ℝ) • D := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty =>
    rw [sum_empty,embed_zero]
    exact Set.mem_smul_set.mpr ⟨0,hz,smul_zero _⟩
  | @insert x s hx ih =>
    rw [sum_insert hx] at hd
    have hh : ∑ i ∈ s, m i ≤ d-m x := by omega
    have hh' : 0 ≤ d-m x := (sum_nonneg (fun i hi => hm i (mem_insert_of_mem hi))).trans hh
    have he : (d:ℝ) = m x + ((d-m x:ℤ):ℝ) := by push_cast; ring
    rw [sum_insert hx,embed_add,embed_zsmul,he,hc.add_smul
      (Int.cast_nonneg (hm x (mem_insert_self _ _))) (Int.cast_nonneg hh')]
    exact Set.add_mem_add (Set.smul_mem_smul_set (hv x (mem_insert_self _ _)))
      (ih (fun i hi => hv i (mem_insert_of_mem hi)) (fun i hi => hm i (mem_insert_of_mem hi)) hh)

variable [Fintype α] [Fintype β] [DecidableEq β] {ρ : α → β}

theorem diluted_delta (v : α → ι → ℤ) {d : ℤ} (hm : ∀ x, 0 ≤ m x)
    (hd : ∀ i, ∑ x ∈ row ρ i, m x ≤ d) :
    embed (relation v m) ∈ (d:ℝ) • delta v ρ := by
  have h (i : β) : ∃ x ∈ cell v ρ i,
      (d:ℝ) • x = embed (∑ x ∈ row ρ i, m x • v x) :=
    Set.mem_smul_set.mp (diluted_sum (convex_convexHull ℝ _) (cell_zero v ρ i) _
      (fun _ hx => in_cell v hx) (fun x _ => hm x) (hd i))
  choose g hg he using h
  refine Set.mem_smul_set.mpr ⟨_,Set.finsetSum_mem_finsetSum univ _ g (fun i _ => hg i),?_⟩
  rw [Finset.smul_sum]
  simp only [he,← embed_sum,row,sum_fiberwise]
  rfl

theorem loss_excluded (hc : Contracting (delta v ρ)) (hj : v j ≠ 0)
    (hm : ∀ x, x ≠ j → 0 ≤ m x) (hr : relation v m = 0) :
    0 ≤ ∑ x ∈ row ρ (ρ j), m x := by
  classical
  by_contra! hlt
  let n := (-m j).toNat + (∑ x, (m x).toNat) + 1
  have hn : 0 < n := Nat.succ_pos _
  let t := m + Pi.single j (n:ℤ)
  have ht : ∀ x, 0 ≤ t x := by
    intro x
    by_cases h : x = j
    · subst x
      simp only [t,Pi.add_apply,Pi.single_eq_same,n]
      omega
    simpa [t,h] using hm x h
  have he : relation v t = n • v j := by
    rw [show t = m + Pi.single j (n:ℤ) from rfl,map_add,hr,zero_add,relation_single,
      natCast_zsmul]
  apply hj
  apply hc.contract hn
  rw [← he,← Int.cast_natCast]
  refine diluted_delta v ht fun i => ?_
  simp only [t,Pi.add_apply,sum_add_distrib,Pi.single_apply,sum_ite_eq',mem_row]
  by_cases hi : ρ j = i
  · subst i
    rw [ite_eq_left rfl]
    omega
  rw [ite_eq_right hi,add_zero]
  have h₁ : (∑ x ∈ row ρ i, m x) ≤ ∑ x ∈ row ρ i, ((m x).toNat:ℤ) :=
    sum_le_sum fun _ _ => Int.self_le_toNat _
  have h₂ : (∑ x ∈ row ρ i, (m x).toNat) ≤ ∑ x, (m x).toNat :=
    sum_le_sum_of_subset (subset_univ _)
  rw [← Nat.cast_sum] at h₁
  unfold n
  omega

end MirrorPeriods.Rows
