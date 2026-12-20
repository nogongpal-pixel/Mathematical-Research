import DK.Pos
import Mathlib.Tactic.LinearCombination

/-! Lower bound for the first small term in Dousse and Kim's decomposition. -/
noncomputable section
namespace DK

def low (n : ℕ) : R :=
  if n % 2 = 0 then
    q^(2*n+2) + q^(3*n) - q^(3*n+1) + q^(3*n+2) + q^(5*n)
  else q^(3*n-1)

private theorem short_b (N : ℕ) : B 1 1 N = (1-q^N) * geom 2 := by
  simp [B, minus, recip]

private theorem via {a b : R} (ha : Pos a) (h : b = a) : Pos b := h.symm ▸ ha

/-- The even geometric block from exponent 0 to exponent a−2. -/
private theorem block {a : ℕ} (ha : a%2 = 0) : Pos ((1-q^a)*geom 2) := by
  obtain ⟨i,rfl⟩ : ∃ i, a = 2*i := ⟨a/2, by omega⟩
  induction i with
  | zero => simpa using pos_zero
  | succ i ih =>
    refine via ((ih (by omega)).add (pos_pow (2*i))) ?_
    linear_combination q^(2*i) * geom_cancel (a := 2) (by decide)

/-- Removing a single even power from the full geometric series. -/
private theorem without {a : ℕ} (ha : a%2 = 0) : Pos (geom 2 - q^a) := by
  refine via ((block ha).add ((pos_pow (a+2)).mul (pos_geom (a := 2) (by decide)))) ?_
  linear_combination q^a * geom_cancel (a := 2) (by decide)

/-- With n = m + 4, the remainder splits into two finite blocks and one punctured series. -/
private theorem even_case (m : ℕ) (he : (m+4)%2 = 0) :
    Pos (q^(2*(m+4+1)) * B 1 1 (m+4-1) * (1+q^(m+4+1)*geom 3) - low (m+4)) := by
  rw [low, if_pos he, short_b, show m+4-1=m+3 by omega]
  have hp := block (a := m) (by omega)
  refine via ((pos_pow (2*m+10)).mul ((((pos_pow 2).mul hp).add
    ((pos_pow (m+6)).mul (without (a := 2*m+4) (by omega)))).add
    (((pos_pow (m+8)).mul hp).mul (pos_geom (a := 3) (by decide))))) ?_
  linear_combination
    q^(2*m+10) * (1 - q^(m+3) + q^(m+2) + q^(m+4)) * geom_cancel (a := 2) (by decide) +
    q^(3*m+15) * geom 2 * geom_cancel (a := 3) (by decide)

/-- With n = m + 3, the monomial removed from the first block is its last term. -/
private theorem odd_case (m : ℕ) (he : (m+3)%2 ≠ 0) :
    Pos (q^(2*(m+3+1)) * B 1 1 (m+3-1) * (1+q^(m+3+1)*geom 3) - low (m+3)) := by
  rw [low, if_neg he, short_b, show m+3-1=m+2 by omega, show 3*(m+3)-1=3*m+8 by omega]
  refine via ((pos_pow (2*m+8)).mul ((block (a := m) (by omega)).add
    (((block (a := m+2) (by omega)).mul (pos_pow (m+4))).mul
      (pos_geom (a := 3) (by decide))))) ?_
  linear_combination q^(3*m+8) * geom_cancel (a := 2) (by decide)

theorem small_bound {n : ℕ} (hn : 4 ≤ n) :
    Pos (q^(2*(n+1)) * B 1 1 (n-1) * (1+q^(n+1)*geom 3) - low n) := by
  by_cases he : n%2 = 0
  · simpa only [Nat.sub_add_cancel hn] using even_case (n-4) (by omega)
  · simpa only [Nat.sub_add_cancel (show 3 ≤ n by omega)] using odd_case (n-3) (by omega)

end DK
end
