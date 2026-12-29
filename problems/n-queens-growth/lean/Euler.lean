import Shift
import GreedyPower

/-! The integer form of monotonicity of (1+1/j)^j and the resulting
factorial ratio bound. All factors are cleared before comparison. -/
namespace QueensShift
open QueensPerm QueensGrowth

private theorem euler_step (j : Nat) (hj : 0 < j) :
    (j+1)^j * (j+1)^(j+1) ≤ j^j * (j+1+1)^(j+1) := by
  have base : j*(j+1+1)+1 = (j+1)*(j+1) := by
    rw [Nat.mul_succ j (j+1),Nat.succ_mul j (j+1)]
    omega
  have delta : (j+1)*(j+1)-(j+1) = j*(j+1) := by
    rw [Nat.succ_mul j (j+1)]
    omega
  have h := bernoulli (j*(j+1+1)) (j+1)
  rw [base,delta,Nat.mul_pow,Nat.mul_pow j] at h
  apply Nat.le_of_mul_le_mul_right (c := j*((j+1)*(j+1))) _
    (Nat.mul_pos hj (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans h (Nat.le_of_eq ?_))
  · rw [Nat.pow_succ (j+1) j]
    ac_rfl
  · rw [Nat.pow_succ j j]
    ac_rfl

theorem euler_mono {b j : Nat} (hb : 0 < b) (h : b ≤ j) :
    (b+1)^b * j^j ≤ b^b * (j+1)^j := by
  induction h with
  | refl => exact Nat.le_of_eq (Nat.mul_comm _ _)
  | @step j le ih =>
    have hj := Nat.lt_of_lt_of_le hb le
    change (b+1)^b * (j+1)^(j+1) ≤ b^b * (j+1+1)^(j+1)
    apply Nat.le_of_mul_le_mul_right (c := j^j * (j+1)^j) _
      (Nat.mul_pos (Nat.pow_pos hj) (Nat.pow_pos (Nat.succ_pos _)))
    refine Nat.le_trans (Nat.le_of_eq ?_)
      (Nat.le_trans (Nat.mul_le_mul ih (euler_step j hj)) (Nat.le_of_eq ?_)) <;> ac_rfl

theorem fact_ratio {b s n : Nat} (hb : 0 < b) (hs : b ≤ s) (hn : s ≤ n) :
    ((b+1)^b)^(n-s) * s^s * fact n ≤ (b^b)^(n-s) * n^n * fact s := by
  induction hn with
  | refl => simp
  | @step n le ih =>
    have h := euler_mono hb (Nat.le_trans hs le)
    have pos := Nat.lt_of_lt_of_le hb (Nat.le_trans hs le)
    rw [Nat.succ_sub le, Nat.pow_succ ((b+1)^b), Nat.pow_succ (b^b), fact,
      Nat.pow_succ (n+1) n]
    apply Nat.le_of_mul_le_mul_right (c := n^n) _ (Nat.pow_pos pos)
    refine Nat.le_trans (Nat.le_of_eq ?_)
      (Nat.le_trans (Nat.mul_le_mul_right (n+1) (Nat.mul_le_mul ih h)) (Nat.le_of_eq ?_)) <;>
      ac_rfl

theorem fact_start {b n : Nat} (hb : 0 < b) (hn : b ≤ n) :
    ((b+1)^b)^(n-b) * fact n ≤ (b^b)^(n-b) * n^n := by
  apply Nat.le_of_mul_le_mul_right (c := b^b) _ (Nat.pow_pos hb)
  rw [Nat.mul_right_comm]
  exact Nat.le_trans (fact_ratio hb (Nat.le_refl b) hn)
    (Nat.mul_le_mul_left _ (fact_power b))

#print axioms euler_mono
#print axioms fact_ratio
#print axioms fact_start
end QueensShift
