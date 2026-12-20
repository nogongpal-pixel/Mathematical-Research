import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The row reduction for Ni's double q-series. -/
namespace Four.Ni
open Finset
variable {R : Type*} [CommRing R]

/-- The shifted factorial (a;Q)ᵢ. -/
def poch (Q a : R) (i : ℕ) : R := ∏ k ∈ range i, (1-a*Q^k)

/-- The terminating Watson sum at x = Q⁻ᵐ, where u and v are inverse shifted factorials. -/
def watson (Q x : R) (u v : ℕ → R) (m : ℕ) : R :=
  ∑ j ∈ range (m+1),
    poch Q x j * poch Q (Q^(m+1)) j * poch (Q^2) Q j * u j^3 * v j * Q^j

/-- Ni, Conjecture 3.1. The inverses are u i = (Q;Q)ᵢ⁻¹ and v i = (−Q;Q)ᵢ⁻¹. -/
def doubleSum (q Q : R) (u v : ℕ → R) (m : ℕ) : R :=
  ∑ i ∈ range (m+1), ∑ j ∈ range (m+1),
    poch Q q (i+j) * poch Q q i * poch Q q j * poch Q (-q) j *
      u i^2 * u j^2 * v j * Q^(i+j)

lemma poch_succ (Q a : R) (i : ℕ) :
    poch Q a (i+1) = poch Q a i * (1-a*Q^i) := by
  simp only [poch, prod_range_succ]

@[simp] lemma poch_zero (Q a : R) : poch Q a 0 = 1 := by simp [poch]
end Four.Ni
