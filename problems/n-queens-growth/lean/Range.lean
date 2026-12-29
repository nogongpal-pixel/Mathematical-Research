import Construction
import Tail

namespace Queens

def Covered (a b : Nat) : Prop :=
  ∀ k, a ≤ k → k < b → Realized k (cap k)

theorem one {a : Nat} (ok : Realized a (cap a)) : Covered a (a+1) :=
  fun k lower upper => (show a = k by omega) ▸ ok

theorem join {a b c : Nat} (lhs : Covered a b) (rhs : Covered b c) : Covered a c :=
  fun k lower upper =>
    if lt : k < b then lhs k lower lt else rhs k (Nat.le_of_not_lt lt) upper

theorem relax {k m : Nat} (ok : Realized k m) (h : m ≤ cap k) : Realized k (cap k) :=
  ok.elim fun ps ⟨l, v, p⟩ =>
    ⟨ps, l, fun x hx => ⟨(v x hx).1, Nat.le_trans (v x hx).2 h⟩, p⟩

theorem useBlock {k b M : Nat} (seed : Realized b M) (h : Nat)
    (certificate : k = b+(2*h+1) ∧ b ≤ h ∧ M ≤ h ∧ h ≤ 4*b ∧
      (2*h+1)%3 ≠ 0 ∧ 4*b+3*(2*h+1) ≤ cap k) : Realized k (cap k) :=
  let ⟨eq, low, fit, high, mod3, bound⟩ := certificate
  extend tail_spec seed eq low fit high mod3 bound

end Queens
