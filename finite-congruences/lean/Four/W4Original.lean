import Four.W4Final

/-! # Original residues

The definitions below filter the indices by their actual residues
modulo four. Z and T follow Jha, Section 8.3. U uses the same
convention for three increasing indices.
-/

namespace Four.WeightFour
open Finset
variable {p : ℕ} [Fact p.Prime]

def Z (p : ℕ) [Fact p.Prime] (s : ℕ) (a : ZMod 4) : ZMod p :=
  ∑ j ∈ Ico 1 p with ((j : ℕ) : ZMod 4) = a, 1 / (j : ZMod p)^s

def T (p : ℕ) [Fact p.Prime] (s t : ℕ) (a b : ZMod 4) : ZMod p :=
  ∑ j ∈ Ico 1 p with ((j : ℕ) : ZMod 4) = a, ∑ k ∈ Ico (j+1) p with ((k : ℕ) : ZMod 4) = b,
    1 / ((j : ZMod p)^s * (k : ZMod p)^t)

def U (p : ℕ) [Fact p.Prime] (s t u : ℕ) (a b c : ZMod 4) : ZMod p :=
  ∑ j ∈ Ico 1 p with ((j : ℕ) : ZMod 4) = a, ∑ k ∈ Ico (j+1) p with ((k : ℕ) : ZMod 4) = b,
    ∑ l ∈ Ico (k+1) p with ((l : ℕ) : ZMod 4) = c,
      1 / ((j : ZMod p)^s * (k : ZMod p)^t * (l : ZMod p)^u)

private lemma rho_iff (hp : 5 < p) (j : ℕ) (a : ZMod 4) :
    rho p j = a ↔ (j : ZMod 4) = -(p : ZMod 4) * a := by
  have h : -(p : ZMod 4) * -(p : ZMod 4) = 1 := by
    rw [← ZMod.natCast_mod p 4]
    rcases Depth.mod_four hp with h|h <;> rw [h] <;> decide
  constructor
  · intro e
    rw [← e, rho, ← mul_assoc, h, one_mul]
  · intro e
    rw [rho, e, ← mul_assoc, h, one_mul]

theorem H1_as_Z (hp : 5 < p) (s a : ℕ) :
    H1 p s a = Z p s (-(p : ZMod 4)*a) := by
  simp only [H1, Z, rho_iff hp]

theorem H2_as_T (hp : 5 < p) (s t a b : ℕ) :
    H2 p s t a b = T p s t (-(p : ZMod 4)*a) (-(p : ZMod 4)*b) := by
  simp only [H2, T, rho_iff hp]

theorem H3_as_U (hp : 5 < p) (s t u a b c : ℕ) :
    H3 p s t u a b c = U p s t u (-(p : ZMod 4)*a) (-(p : ZMod 4)*b) (-(p : ZMod 4)*c) := by
  simp only [H3, U, rho_iff hp]

/-- Jha's residue convention. Here r = 1 if p ≡ 3 mod 4 and r = 3 if p ≡ 1 mod 4. -/
theorem weight_four_original (hp : 5 < p) :
    let r := -(p : ZMod 4)
    4 * T p 1 3 2 0 = 2 * T p 1 3 0 0 - Z p 4 r ∧
    36 * U p 1 1 2 r 2 r =
      -4 * U p 1 1 2 0 0 0 - 2 * T p 1 3 0 0 + 2 * Z p 4 r - Z p 2 r ^ 2 ∧
    72 * U p 1 1 2 r 2 (-r) =
      40 * U p 1 1 2 0 0 0 + 32 * T p 1 3 0 0 + Z p 4 r + 10 * Z p 2 r ^ 2 := by
  have h₂ : -(p : ZMod 4) * 2 = 2 := by
    rw [← ZMod.natCast_mod p 4]
    rcases Depth.mod_four hp with h|h <;> rw [h] <;> decide
  simpa only [H1_as_Z hp, H2_as_T hp, H3_as_U hp, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    mul_zero, mul_one, h₂, show (3 : ZMod 4) = -1 by decide, mul_neg_one] using weight_four hp

end Four.WeightFour
