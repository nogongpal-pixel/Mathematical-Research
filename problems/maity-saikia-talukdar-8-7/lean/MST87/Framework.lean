import MST87.Parameters
import Mathlib.Data.Int.ModEq

/-!
Specialization of Radu's finite criterion to a family of six exponents.
The analytic implication is an explicit hypothesis. Nothing in this file
postulates its truth. The final modulus and the product parameters are free.
-/
namespace MST87

/-- 12 times the sum in the criterion after clearing the common positive
denominator 24m.
Requiring this for every x,y bounds the sum for each λ in the cusp minimum. -/
def scaled (v : Powers) (x y : ℕ) : ℤ :=
  12 * (v.a : ℤ) * (Nat.gcd (1*x) y : ℤ)^2 -
  6 * (v.d : ℤ) * (Nat.gcd (2*x) y : ℤ)^2 +
  4 * (v.b : ℤ) * (Nat.gcd (3*x) y : ℤ)^2 -
  3 * (v.e : ℤ) * (Nat.gcd (4*x) y : ℤ)^2 -
  2 * (v.f : ℤ) * (Nat.gcd (6*x) y : ℤ)^2 +
  (v.c : ℤ) * (Nat.gcd (12*x) y : ℤ)^2

/-- The implication supplied by Radu (2009), Lemma 4.5, for zero auxiliary
exponents, M=12, N=168, κ=1, and the displayed sign pattern. Restricting
m to divisors of 168² suffices for the prime-support condition. -/
def FiniteCriterion (coefficients : Powers → ℕ → ℤ) : Prop :=
  ∀ (v : Powers) (m t w s i u : ℕ),
    Admissible v m t w s →
    (∀ x y : ℕ, 0 ≤ scaled v x y) →
    Member m t w i →
    (∀ j, Member m t w j → i ≤ j) →
    0 < u →
    (∀ j, Member m t w j → ∀ n, Within m w s i n →
      coefficients v (m*n+j) ≡ 0 [ZMOD (u : ℤ)]) →
    ∀ j, Member m t w j → ∀ n : ℕ,
      coefficients v (m*n+j) ≡ 0 [ZMOD (u : ℤ)]

def Residue (b : ℕ) : Prop := b = 1365 ∨ b = 2373 ∨ b = 2877

/-- The exact finite obligation to be supplied by the coefficient programs. -/
def Initial (t : ℕ → ℤ) : Prop :=
  ∀ b, Residue b → ∀ n : ℕ, n ≤ 4079 → t (3528*n+b) ≡ 0 [ZMOD 512]

def AllIndices (t : ℕ → ℤ) : Prop :=
  ∀ b, Residue b → ∀ n : ℕ, t (3528*n+b) ≡ 0 [ZMOD 512]

theorem size_of_input (b n : ℕ) (hb : Residue b) (hn : n ≤ 4079) :
    3528*n+b ≤ 14393589 := by
  unfold Residue at hb
  omega

end MST87
