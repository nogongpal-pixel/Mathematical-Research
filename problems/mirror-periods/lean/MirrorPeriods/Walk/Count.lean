module

public import MirrorPeriods.Walk.Vertices
public import Mathlib.Data.Set.Card

/-!
# The vertex count stays fixed
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Walk

abbrev Edge := {p : Fin 3 × Fin 3 // p.1 ≠ p.2}
variable {n : ℕ}

def vertex (b : Bits n) (i : Bool × Edge) : E :=
  let x := corner b i.2.val.1 i.2.val.2
  if i.1 then x else -x

theorem vertex_range (b : Bits n) : Set.range (vertex b) = corners b := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨s, ⟨⟨j, k⟩, h⟩⟩, rfl⟩
    exact ⟨j, k, h, by cases s <;> simp [vertex]⟩
  · rintro _ ⟨j, k, h, rfl | rfl⟩
    exacts [⟨(true, ⟨(j, k), h⟩), rfl⟩, ⟨(false, ⟨(j, k), h⟩), rfl⟩]

theorem corner_inj (b : Bits n) {j k l m : Fin 3} (h : j ≠ k)
    (he : corner b j k = corner b l m) : j = l ∧ k = m := by
  refine ⟨((coord_bounds b j l m).2.1 ?_).symm, ((coord_bounds b k l m).2.2 ?_).symm⟩
  all_goals simp [← he, coord_corner, h, h.symm]

theorem vertex_inj (b : Bits n) : Function.Injective (vertex b) := by
  rintro ⟨u, ⟨⟨j, k⟩, hjk⟩⟩ ⟨v, ⟨⟨l, m⟩, hlm⟩⟩ he
  have hz := congrFun he 2
  cases u <;> cases v
  all_goals norm_num [vertex, corner_height] at hz
  all_goals simp [vertex] at he ⊢
  all_goals exact corner_inj b hjk he

theorem twelve (b : Bits n) : ((newton (law b)).extremePoints ℝ).ncard = 12 := by
  rw [vertices, ← vertex_range, Set.ncard_range_of_injective (vertex_inj b),
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool]
  decide

end MirrorPeriods.Walk
