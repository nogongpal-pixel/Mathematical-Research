import Lang12.Slope
import Mathlib.Algebra.Order.Field.Rat

namespace Lang12

/-- A necessary condition for strict coefficient alternation. -/
def opposite (x y : ℚ) := (x < 0 ∧ 0 < y) ∨ (0 < x ∧ y < 0)

theorem not_alternating : ¬opposite result slope :=
  fun h => h.elim (fun h₁ => (not_lt_of_ge slope_negative.le) h₁.2)
    (fun h₂ => (not_lt_of_ge negative.le) h₂.1)

end Lang12
