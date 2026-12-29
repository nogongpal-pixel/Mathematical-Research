import Std

/-!
# Geometry of quarter-turn symmetric placements

For order n = 4k + 1 - c with c = 0 or 1, the doubled centered
coordinates in each direction are 2i - (n+1) for i from 1 to n.
A placement is a predicate on these coordinates, so a reordering of
queens does not change the counted object.
-/

namespace QueensGeometry

abbrev Cell := Int × Int
abbrev Config := Cell → Prop

abbrev Primary (p : Cell) (i : Int) : Prop := i = p.1 ∨ i = p.2

abbrev Label (c : Int) (p : Cell) (d : Int) : Prop :=
  d = ((p.1 - p.2).natAbs : Int) ∨ d = p.1 + p.2 - c

abbrev Valid (k : Nat) (p : Cell) : Prop :=
  1 ≤ p.1 ∧ p.1 ≤ 2*(k : Int) ∧ 1 ≤ p.2 ∧ p.2 ≤ 2*(k : Int) ∧ p.1 ≠ p.2

/-- An oriented perfect matching of distances with disjoint diagonal labels. -/
structure Matching (k : Nat) (c : Int) (P : Config) : Prop where
  bounds : ∀ p, P p → Valid k p
  cover : ∀ i : Int, 1 ≤ i → i ≤ 2*(k : Int) → ∃ p, P p ∧ Primary p i
  prim : ∀ p q, P p → P q → ∀ i, Primary p i → Primary q i → p = q
  diag : ∀ p q, P p → P q → ∀ d, Label c p d → Label c q d → p = q

end QueensGeometry
