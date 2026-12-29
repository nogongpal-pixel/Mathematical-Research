import Codes
import AMGM

/-! Entropy and cross-entropy bounds with exact integer arithmetic.

If N = w.length, M = w.sum and D = ∏ wᵢ^wᵢ, then
  M^M ≤ N^M D   iff   H(w/M) ≤ log N.
The second inequality is the corresponding cross-entropy bound for a uniform
target distribution. The lemmas below allow arbitrary integer powers for
comparison with the fourth power and arbitrary exponential tolerances. -/

namespace QueensGrowth
open QueensAMGM

variable {w : List Nat} {x y d : Nat}

theorem moment_pos (w : List Nat) (pos : ∀ a ∈ w, 0 < a) : 0 < moment w := by
  apply prod_pos
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact Nat.pow_pos (pos a ha)

theorem entropy_bound (w : List Nat) (pos : ∀ a ∈ w, 0 < a) :
    w.sum ^ w.sum ≤ w.length ^ w.sum * moment w := by
  let D := prod w
  let t := reciprocals D w
  obtain ⟨l,s,p⟩ := reciprocal_facts w D (fun _ h => divides_prod h)
  have est := amgm t
  unfold t at est
  rw [l,s,Nat.mul_pow] at est
  apply Nat.le_of_mul_le_mul_right (c := D^w.sum) _ (Nat.pow_pos (prod_pos pos))
  calc
    w.sum ^ w.sum * D ^ w.sum =
        (prod t * w.sum ^ w.sum) * moment w := by
      rw [← p]
      unfold t
      ac_rfl
    _ ≤ (w.length ^ w.sum * D ^ w.sum) * moment w := Nat.mul_le_mul_right _ est
    _ = _ := by ac_rfl

theorem pow_flip (a b c : Nat) : (a^b)^c = (a^c)^b := by
  rw [← Nat.pow_mul, Nat.mul_comm b c, Nat.pow_mul]

/-- An entropy lower estimate exp(d H) ≥ x/y implies x ≤ y N^d. -/
theorem entropy_to_support (pos : ∀ a ∈ w, 0 < a) (mass : 0 < w.sum)
    (est : x ^ w.sum * moment w ^ d ≤ y ^ w.sum * (w.sum ^ w.sum) ^ d) :
    x ≤ y * w.length ^ d := by
  have h := Nat.le_trans est
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (entropy_bound w pos) d))
  rw [Nat.mul_pow, ← Nat.mul_assoc] at h
  have h' := Nat.le_of_mul_le_mul_right h (Nat.pow_pos (moment_pos w pos))
  rw [pow_flip w.length, ← Nat.mul_pow] at h'
  exact le_pow_cancel mass h'

/-- Cross entropy of a uniform distribution against a positive reference. -/
theorem cross_to_support (pos : ∀ a ∈ w, 0 < a) (sz : 0 < w.length)
    (est : x ^ w.length * (w.sum ^ w.length) ^ d ≤ y ^ w.length * prod w ^ d) :
    x * w.length ^ d ≤ y := by
  have h := Nat.le_trans
    (Nat.mul_le_mul_left (x^w.length) (Nat.pow_le_pow_left (amgm w) d)) est
  rw [Nat.mul_pow, Nat.mul_comm (prod w ^ d), ← Nat.mul_assoc] at h
  have h' := Nat.le_of_mul_le_mul_right h (Nat.pow_pos (prod_pos pos))
  rw [pow_flip w.length, ← Nat.mul_pow] at h'
  exact le_pow_cancel sz h'

#print axioms entropy_to_support
#print axioms cross_to_support
end QueensGrowth
