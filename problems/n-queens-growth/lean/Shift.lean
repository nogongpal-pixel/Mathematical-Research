import Scale
import Entropy

/-! Uniform control of a product of shifted factorials. This replaces the
integral estimate on log(1 + η x⁻⁴) by a finite inequality. -/

namespace QueensShift
open QueensPerm QueensGrowth

def rise (t : Nat) : Nat → Nat
  | 0 => 1
  | K+1 => (K+1+t) * rise t K

theorem zero_shift (K : Nat) : rise 0 K = fact K := by
  induction K with
  | zero => rfl
  | succ K ih => simp [rise, fact, ih]

theorem shift_once (K t : Nat) : rise t (K+1) = (t+1) * rise (t+1) K := by
  induction K with
  | zero => simp [rise, Nat.add_comm]
  | succ K ih =>
    rw [rise, ih, rise, show K+1+1+t = K+1+(t+1) by omega]
    ac_rfl

theorem pascal (K t : Nat) :
    rise (t+1) (K+1) = rise t (K+1) + (K+1)*rise (t+1) K := by
  rw [shift_once K t, ← Nat.add_mul, Nat.add_comm (t+1), rise]

theorem shifted (K t L : Nat) :
    rise t K * L^K ≤ fact K * (L+1)^(K+t) := by
  induction K generalizing t with
  | zero =>
    simp only [rise, fact, Nat.pow_zero, Nat.one_mul, Nat.zero_add]
    exact Nat.pow_pos (Nat.succ_pos _)
  | succ K ih =>
    induction t with
    | zero =>
      rw [zero_shift, Nat.add_zero]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
    | succ t h =>
      rw [pascal, Nat.add_mul]
      refine Nat.le_trans (Nat.add_le_add h (d := (K+1) *
        (fact K * (L+1)^(K+(t+1))) * L) ?_) ?_
      · rw [Nat.pow_succ L, ← Nat.mul_assoc, Nat.mul_assoc (K+1)]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (ih (t+1)))
      · rw [show K+(t+1) = K+1+t by omega, ← Nat.mul_assoc (K+1), ← show fact (K+1) = (K+1)*fact K by rfl,
            show K+1+(t+1) = K+1+t+1 by omega, Nat.pow_succ (L+1), ← Nat.mul_assoc,
            Nat.mul_add, Nat.mul_one, Nat.add_comm]
        exact Nat.le_refl _

theorem bernoulli (L n : Nat) : (L+1)^n * (L+1-n) ≤ L^n * (L+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (L+1)*(L+1-(n+1)) ≤ (L+1-n)*L := by
      by_cases hn : n ≤ L
      · have le := Nat.mul_le_mul_left L hn
        rw [Nat.mul_comm _ L, Nat.succ_mul, Nat.mul_sub, Nat.mul_sub, Nat.mul_succ L n, Nat.mul_succ L L]
        omega
      · rw [show L+1-(n+1) = 0 by omega, Nat.mul_zero]; exact Nat.zero_le _
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_left _ h) ?_
    rw [← Nat.mul_assoc, Nat.mul_right_comm (L^n) L (L+1)]
    exact Nat.mul_le_mul_right _ ih

theorem doubling {L n : Nat} (h : 2*n ≤ L) : (L+1)^n ≤ 2*L^n := by
  apply Nat.le_of_mul_le_mul_right (c := L+1) _ (Nat.succ_pos _)
  calc
    _ ≤ (L+1)^n * ((L+1-n) * 2) := Nat.mul_le_mul_left _ (by omega)
    _ = (L+1)^n * (L+1-n) * 2 := by ac_rfl
    _ ≤ L^n * (L+1) * 2 := Nat.mul_le_mul_right _ (bernoulli L n)
    _ = _ := by ac_rfl

end QueensShift
