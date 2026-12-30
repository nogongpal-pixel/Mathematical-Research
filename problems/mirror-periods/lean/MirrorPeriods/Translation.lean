module

public import MirrorPeriods.Lambda

/-!
# Translating a Minkowski sum by the sum of base exponents

The lattice polytope in Adolphson–Sperber uses absolute vectors a_x
and the point δ = ∑ b_i. Subtracting b_i in row i gives the centered
polytope used in our Gauss congruences.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace MirrorPeriods.AS
open MirrorPeriods.Lattice Variables Rows

variable {α β ι : Type} [Fintype α] [Fintype β] [DecidableEq β]

def shifted (a : α → ι → ℤ) (b : β → ι → ℤ) (ρ : α → β) (x : α) : ι → ℤ :=
  a x - b (ρ x)

def absoluteCell (a : α → ι → ℤ) (b : β → ι → ℤ) (ρ : α → β) (i : β) : Set (ι → ℝ) :=
  convexHull ℝ (insert (embed (b i)) ((fun x => embed (a x)) '' (row ρ i : Set α)))

def polytope (a : α → ι → ℤ) (b : β → ι → ℤ) (ρ : α → β) : Set (ι → ℝ) :=
  ∑ i, absoluteCell a b ρ i

def Distinguished (a : α → ι → ℤ) (b : β → ι → ℤ) (ρ : α → β) : Prop :=
  ∀ u : ι → ℤ, embed u ∈ interior (polytope a b ρ) ↔ u = ∑ i, b i

omit [Fintype β] in
theorem translate_cell (a : α → ι → ℤ) (b : β → ι → ℤ) (ρ : α → β) (i : β) :
    absoluteCell a b ρ i = {embed (b i)} + cell (shifted a b ρ) ρ i := by
  rw [absoluteCell, Set.singleton_add]
  change _ = embed (b i) +ᵥ cell (shifted a b ρ) ρ i
  rw [cell, ← convexHull_vadd, Set.vadd_set_insert, vadd_eq_add, add_zero,
    ← Set.image_vadd, Set.image_image]
  refine congrArg (convexHull ℝ) (congrArg (insert (embed (b i))) (Set.image_congr fun x hx => ?_))
  rw [vadd_eq_add, shifted, mem_row.mp hx, ← embed_add, add_sub_cancel]

theorem translate_sum (a : α → ι → ℤ) (b : β → ι → ℤ) (ρ : α → β) :
    polytope a b ρ = embed (∑ i, b i) +ᵥ delta (shifted a b ρ) ρ := by
  have h : embed (∑ i, b i) = ∑ i, embed (b i) := by
    ext x
    simp [embed, Finset.sum_apply]
  simp only [polytope, translate_cell, sum_add_distrib, Set.finsetSum_singleton, h, delta, ← Set.image_vadd, vadd_eq_add]
  exact Set.singleton_add

theorem centered {a : α → ι → ℤ} {b : β → ι → ℤ} {ρ : α → β} (h : Distinguished a b ρ) :
    Fano (delta (shifted a b ρ) ρ) := by
  have he := translate_sum a b ρ
  have hint (u : ι → ℤ) :
      embed u ∈ interior (delta (shifted a b ρ) ρ) ↔ u = 0 := by
    simpa [he, interior_vadd, Set.mem_vadd_set_iff_neg_vadd_mem, embed_add, vadd_eq_add]
      using h ((∑ i, b i) + u)
  exact ⟨convex_sum _ (fun _ _ => convex_convexHull ℝ _), by simpa using (hint 0).mpr rfl,
    fun u => (hint u).mp⟩

end MirrorPeriods.AS
