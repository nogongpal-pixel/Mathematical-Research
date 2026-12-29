import Std

namespace Queens

abbrev Edge := Nat × Nat

def Valid (k : Nat) (p : Edge) : Prop :=
  1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 2*k

def Compatible (p q : Edge) : Prop :=
  p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 ∧
  p.2-p.1 ≠ q.2-q.1 ∧ p.1+p.2 ≠ q.1+q.2 ∧
  p.2-p.1 ≠ q.1+q.2 ∧ q.2-q.1 ≠ p.1+p.2 ∧
  p.2-p.1+1 ≠ q.1+q.2 ∧ q.2-q.1+1 ≠ p.1+p.2

end Queens
