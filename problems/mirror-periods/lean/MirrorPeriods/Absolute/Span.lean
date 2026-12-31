module

public import MirrorPeriods.Absolute.Loss
public import MirrorPeriods.Absolute.Compatibility

/-!
# Relative interiors and minimal negative supports
-/

@[expose] public section
noncomputable section
open MvPowerSeries Finset
open scoped Classical
namespace MirrorPeriods.AS

open MirrorPeriods.Lattice Variables Rows

variable {α β ι : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable {a : α → ι → ℤ} {b : β → ι → ℤ} {ρ : α → β} {j : α} {m : α → ℤ}

def RelativeDistinguished (a : α → ι → ℤ) (b : β → ι → ℤ) (ρ : α → β) : Prop :=
  ∀ u : ι → ℤ, embed u ∈ intrinsicInterior ℝ (polytope a b ρ) ↔ u = ∑ i, b i

def Minimal (a : α → ι → ℤ) (b : β → ι → ℤ) (ρ : α → β) (p : Option (β ⊕ α)) : Prop :=
  ∀ l, CayleyRelation a b ρ l → nsupp p (initial+l) ⊆ nsupp p initial →
    nsupp p (initial+l) = nsupp p initial

omit [DecidableEq α] in
theorem centered_relative (h : RelativeDistinguished a b ρ) :
    Contracting (delta (shifted a b ρ) ρ) := by
  apply contracting_translated (D := delta (shifted a b ρ) ρ) (convex_sum _ (fun _ _ => convex_convexHull ℝ _)) (∑ i, b i)
  simpa only [RelativeDistinguished,translate_sum] using h

theorem original_under_contraction (h : Contracting (delta (shifted a b ρ) ρ))
    (p : β ⊕ α) (e : β ⊕ α → ℤ) :
    ∃ z : ℤ, (z:ℚ) = asCoefficient a b ρ p e := by
  rw [original_matches]
  rcases p with i|j
  · by_cases hi : ∃ x, ρ x = i
    · rw [coefficient,dite_eq_left hi]
      exact integral_coordinate_contracting h .base hi.choose e
    exact ⟨if e = Pi.single (.inl i) 1 then 1 else 0, by
      simp [coefficient,hi,apply_ite Int.cast]⟩
  exact integral_coordinate_contracting h .label j e

/-- Intrinsic interior in the actual affine span, tested against the ambient integer lattice. -/
theorem relative_6_3 (h : RelativeDistinguished a b ρ)
    (p : β ⊕ α) (e : β ⊕ α → ℤ) : ∃ z : ℤ, (z:ℚ) = asCoefficient a b ρ p e :=
  original_under_contraction (centered_relative h) p e

omit [DecidableEq α] in
theorem base_bounds (h : Contracting (delta (shifted a b ρ) ρ))
    (hne : ∀ x, a x ≠ b (ρ x)) (p : Option (β ⊕ α)) {l : β ⊕ α → ℤ}
    (hl : CayleyRelation a b ρ l) (hm : ∀ x, p ≠ some (.inr x) → 0 ≤ l (.inr x))
    (i : β) : l (.inl i) ≤ 0 := by
  rw [eq_neg_of_add_eq_zero_left (hl.2 i),neg_nonpos]
  by_cases hp : ∃ j, p = some (.inr j) ∧ ρ j = i
  · obtain ⟨j,rfl,rfl⟩ := hp
    have hv : shifted a b ρ j ≠ 0 := sub_ne_zero.mpr (hne j)
    have hr := (cayley_iff a b ρ (fun x => l (.inr x))).mp
      (by rw [recover hl]; exact hl)
    exact loss_excluded h hv (fun x hx => hm x (by simp [hx.symm])) hr
  exact sum_nonneg fun x hx => hm x (fun ht => hp ⟨x,ht,mem_row.mp hx⟩)

omit [DecidableEq α] in
theorem minimal_supports (h : Contracting (delta (shifted a b ρ) ρ))
    (hne : ∀ x, a x ≠ b (ρ x)) (p : Option (β ⊕ α)) : Minimal a b ρ p := by
  intro l hl hs
  have hm (x : α) (hx : p ≠ some (.inr x)) : 0 ≤ l (.inr x) := by
    by_contra! he
    have hn : Sum.inr x ∈ nsupp p (initial+l) := ⟨hx,by simpa [initial] using he⟩
    exact lt_irrefl (0:ℤ) (hs hn).2
  exact (nsupp_eq _ _).mpr ⟨fun i _ => base_bounds h hne p hl hm i,hm⟩

end MirrorPeriods.AS
