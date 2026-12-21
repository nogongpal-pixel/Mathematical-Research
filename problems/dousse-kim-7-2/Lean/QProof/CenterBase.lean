import Init

/-!
Dousse--Kim 7.2. The generating polynomial is defined by the exact coefficient
recurrence in Dousse--Kim (2.3), extended by zero off its support.
-/
namespace DK72

def F : Nat → Nat → Nat → Nat
  | 0, _, d => if d = 0 then 1 else 0
  | _+1, 0, d => if d = 0 then 1 else 0
  | m+1, n+1, d => F (m+1) n d +
      if n+1 ≤ d then F m (n+1) (d-(n+1)) + F m n (d-(n+1)) else 0
termination_by m n _ => m + n

def Unimodal (a : Nat → Nat) : Prop :=
  ∃ p, (∀ j, j < p → a j ≤ a (j+1)) ∧ (∀ j, p ≤ j → a (j+1) ≤ a j)

def Wings (m n : Nat) : Prop :=
  (∀ j, 2*j+1 ≤ m*n → F m n j ≤ F m n (j+1)) ∧
  (∀ j, m*n+m ≤ 2*j+1 → F m n (j+1) ≤ F m n j)

def Central (m n : Nat) : Prop :=
  ∀ d, m*n < 2*d → 2*d < m*n+m → F m n (d-1) + F m n (d+1) ≤ 2*F m n d

end DK72
