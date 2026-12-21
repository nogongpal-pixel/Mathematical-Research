import Four.W4Color01
import Four.W4Color10
import Four.W4Color11
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Descent to the prime field

Applying the polynomial identity at both signs of the fourth root
separates its two components even when −1 is a square in the prime
field. Four of these rows occur in the integer certificates. -/

namespace Four.WeightFour
open Four.Arithmetic Four.Linear
variable {p : ℕ} [Fact p.Prime]

private theorem descend (hp : 5 < p) (x y : ZMod p)
    (h : ∀ i : AlgebraicClosure (ZMod p), i^2 = -1 →
      let f := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
      f x + i * f y = 0) :
    x = 0 ∧ y = 0 := by
  let f := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure (ZMod p))
    (show 0 < 2 by decide)
  have ha : f x + i * f y = 0 := h i hi
  have hb : f x + -i * f y = 0 := h (-i) (by rw [neg_sq,hi])
  have h₂ : (2 : ZMod p) ≠ 0 := Depth.nz hp (n := 2) (by decide) (by decide)
  have h2x : 2 * x = 0 := by
    apply f.injective
    rw [map_mul, map_ofNat, map_zero]
    linear_combination ha + hb
  have hx := (mul_eq_zero.mp h2x).resolve_left h₂
  rw [hx, map_zero, zero_add] at ha
  have hni : i ≠ 0 := fun e => by simp [e] at hi
  have ez : ∀ {u : ZMod p}, f u = 0 → u = 0 := fun h => f.injective (h.trans (map_zero f).symm)
  exact ⟨hx, ez ((mul_eq_zero.mp ha).resolve_left hni)⟩

/-- The three substitutions provide six scalar equations, including the
two imaginary components not needed by the integer certificates. -/
theorem component_rows (hp : 5 < p) :
    ev (Wvec p) r1132 1 = 0 ∧ ev (Wvec p) r1133 1 = 0 ∧
    ev (Wvec p) r1134 1 = 0 ∧ aux10 p = 0 ∧
    ev (Wvec p) r1136 1 = 0 ∧ aux11 p = 0 := by
  obtain ⟨h₀,h₁⟩ := descend hp (ev (Wvec p) r1132 1) (ev (Wvec p) r1133 1)
    (fun i hi => component_01 hp i hi)
  obtain ⟨h₂,h₃⟩ := descend hp (ev (Wvec p) r1134 1) (aux10 p)
    (fun i hi => component_10 hp i hi)
  exact ⟨h₀,h₁,h₂,h₃,descend hp _ _ (fun i hi => component_11 hp i hi)⟩

end Four.WeightFour
