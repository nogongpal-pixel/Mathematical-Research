import EulerCross

/-!
# A factorial comparison at a fixed upper Euler quotient

Multiplying the one-step Euler inequalities from j through R−1 gives
a uniform estimate for the ratio of factorials. Both factorials and
powers are kept as natural numbers throughout.
-/

namespace QueensGreedy
open QueensPerm

theorem euler_factorial {j R b : Nat} (hj : 0 < j) (le : j ≤ R) (hb : 0 < b) :
    (b^(b+1))^(R-j) * R^R * fact j ≤
    ((b+1)^(b+1))^(R-j) * j^j * fact R := by
  induction le with
  | refl => simp
  | @step n le ih =>
    have hn := Nat.lt_of_lt_of_le hj le
    have base := QueensGrid.euler_cross hn hb
    have step := Nat.mul_le_mul_right (n+1) (Nat.mul_le_mul ih base)
    rw [Nat.succ_sub le,Nat.pow_succ (b^(b+1)),Nat.pow_succ ((b+1)^(b+1)),
      Nat.pow_succ (n+1) n,fact]
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := n) hn)
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans step (Nat.le_of_eq ?_)) <;> ac_rfl

#print axioms euler_factorial
end QueensGreedy
