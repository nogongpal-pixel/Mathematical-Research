import KS.Basic

/-! # Two elementary involutions for binary quadratic forms
For m = 3 mod 8 use x² + 2yz. For m = 5 mod 8 use x² + 4yz.
The second case is Zagier's involution; in the first case we must
also account for a wedge between the usual pieces. -/

namespace KS.Quad
abbrev Tri := ℤ × ℤ × ℤ

def form (h : ℤ) (p : Tri) : ℤ := p.1 ^ 2 + h * p.2.1 * p.2.2

def Pos (p : Tri) : Prop := 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2

def zag (a : ℤ) : Tri → Tri
  | (x,y,z) =>
    if 2*y < x then (x-2*y, z+a*(x-y), y)
    else if a*(x+z) < y then (x+2*z, z, y-a*(x+z))
    else if a*(y-x) < z then (2*y-x, y, z+a*(x-y))
    else if 0 < 3*x-2*y+2*z then (3*x-2*y+2*z, 2*x+2*z-y, 2*y-2*x-z)
    else (2*y-3*x-2*z, 2*y-2*x-z, 2*x+2*z-y)

def Valid (a h : ℤ) (p : Tri) : Prop :=
  Pos (zag a p) ∧ form h (zag a p) = form h p ∧
  zag a (zag a p) = p ∧ (zag a p = p ↔ p.1 = p.2.1)

set_option maxHeartbeats 800000

lemma wedge {x y z : ℤ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hi : 2*x + z < 2*y) (hj : y < 2*(x+z))
    (ho : x % 2 = 1) (hv : y % 2 = 1) (hw : z % 2 = 1)
    (hn : y ≠ 2*x+z) :
    Valid 2 2 (x,y,z) := by
  by_cases hc : 0 < 3*x-2*y+2*z <;>
    simp (disch := omega) only [Valid, zag, Pos, form, Prod.mk.injEq, if_pos, if_neg]
  all_goals exact ⟨by omega, by ring, by omega, by omega⟩
end KS.Quad
