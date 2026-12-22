import Base

noncomputable section
open Finset
namespace Hook

/-- The series for a marked row, evaluated at the integer weight z.
    The list contains actual shorter part sizes. -/
def row (p : ℤ → ℝ) (k : ℕ) : List ℕ → ℕ → ℤ → ℝ
  | _, 0, _ => 0
  | [], h+1, z => p (z - ↑((h+1)*k))
  | j::js, h+1, z =>
      row p k js (h+1) z - row p k js (h+1) (z-j) + row p k (j::js) h (z-j)
termination_by js h _ => js.length + h
decreasing_by all_goals simp_all

lemma row_zero (p : ℤ → ℝ) (k : ℕ) (l : List ℕ) (z : ℤ) : row p k l 0 z = 0 := by
  rw [row]

def allowed (M : ℕ) (S : Finset ℕ) (k : ℕ) : Prop :=
  0 < k ∧ k % M ∈ S

/-- Sizes k-j-1 at the first k in the arithmetic progression. -/
def short (M : ℕ) (S : Finset ℕ) (s a : ℕ) : List ℕ :=
  (offsets M S s a).map fun j => start M s a - (j+1)

def block (p : ℤ → ℝ) (M k : ℕ) (js : List ℕ) (h l b n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1),
    row p (k+M*i) (js.map (· + M*i)) h ((n:ℤ) - ↑(b + (l*M)*i))

def productHooks (p : ℤ → ℝ) (M : ℕ) (S : Finset ℕ) (t n : ℕ) : ℝ :=
  ∑ a ∈ range t, ∑ s ∈ S, block p M (start M s a) (short M S s a) (t-a) 0 0 n

end Hook
