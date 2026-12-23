import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Defs

/-!
Numerical hypotheses for Radu's criterion at M = 12, N = 168, zero auxiliary
vector, and exponents (a, -d, b, -e, -f, c) in divisor order. All inequalities
are cleared of denominators. The general implication is specified in Framework.
-/
namespace MST87

structure Powers where
  a : ℕ
  d : ℕ
  b : ℕ
  e : ℕ
  f : ℕ
  c : ℕ

def exponents : Powers := ⟨503, 248, 3, 1, 3, 1⟩

/-- The fixed level has prime divisors 2, 3 and 7. -/
def levelIndex : ℕ := 168 * 3 * 4 * 8 / (2 * 3 * 7)

def Admissible (v : Powers) (m t w s : ℕ) : Prop :=
  0 < m ∧ t < m ∧ Nat.gcd (m^2-1) 24 = 1 ∧ m ∣ 168^2 ∧ 12 ∣ m*168 ∧
  24 ∣ 168 ∧ 8 ∣ 168 ∧ (24*m) ∣ (24*t+w)*168 ∧
  v.a + 3*v.b + 12*v.c = w + 2*v.d + 4*v.e + 6*v.f ∧
  v.a + v.b + v.c = s + v.d + v.e + v.f

/-- Row for a complete positive residue, including the 24 in the orbit modulus. -/
def Member (m t w i : ℕ) : Prop :=
  i < m ∧ ∃ u : ℕ, Nat.Coprime u (24*m) ∧ i = (t*u^2+(u^2-1)/24*w)%m

/-- n ≤ (s [Γ : Γ₀(168)] - w/m)/24 - i/m, cleared of denominators. -/
def Within (m w s i n : ℕ) : Prop :=
  24*m*n + w + 24*i ≤ m*s*levelIndex

theorem parameters : Admissible exponents 882 341 6 255 := by
  unfold Admissible
  decide

theorem level_index : levelIndex = 384 := by decide

theorem bound_exact (n : ℕ) : Within 882 6 255 341 n ↔ n ≤ 4079 := by
  change 21168 * n + 6 + 24 * 341 ≤ 86365440 ↔ n ≤ 4079
  omega

end MST87
