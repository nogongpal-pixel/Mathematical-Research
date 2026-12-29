import GeometryDefs

/-! Pairwise compatibility for the quotient matching, independent of either
orientation and valid for either parity of the board. -/
namespace QueensOrient
open QueensGeometry

abbrev Edge := Cell

def Apart (c : Int) (p q : Edge) : Prop :=
  (∀ i, Primary p i → Primary q i → False) ∧
  (∀ d, Label c p d → Label c q d → False)

end QueensOrient
