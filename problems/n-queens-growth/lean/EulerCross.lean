import Euler
import Tilt

/-! The upper Euler quotients decrease, so each lower Euler quotient is
bounded by every upper one. The proof is entirely over natural numbers. -/
namespace QueensGrid

private theorem upper_step {j : Nat} (hj : 0 < j) :
    (j+1+1)^(j+1+1) * j^(j+1) ≤ (j+1)^(j+1+1) * (j+1)^(j+1) := by
  let m := j+1
  let y := j*(j+1+1)
  have pos : 0 < y := Nat.mul_pos hj (Nat.succ_pos _)
  have square : y+1 = m*m := by
    unfold y m
    rw [Nat.mul_succ j (j+1),Nat.succ_mul j (j+1)]
    omega
  have cmp : (m+1)*y ≤ m*(y+m) := by
    rw [Nat.succ_mul,Nat.mul_add]
    omega
  have bern := QueensAzuma.power_lower y m
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = y^m * ((m+1)*y) := by
      rw [Nat.pow_succ (j+1+1) (j+1)]
      unfold y m
      rw [Nat.mul_pow j]
      ac_rfl
    _ ≤ y^m * (m*(y+m)) := Nat.mul_le_mul_left _ cmp
    _ = m * ((y+m)*y^m) := by ac_rfl
    _ ≤ m * (y*(y+1)^m) := Nat.mul_le_mul_left _ bern
    _ = _ := by
      rw [square,Nat.mul_pow m m,Nat.pow_succ (j+1) (j+1)]
      unfold m
      ac_rfl

theorem euler_anti {b j : Nat} (hb : 0 < b) (h : b ≤ j) :
    (j+1)^(j+1) * b^(b+1) ≤ j^(j+1) * (b+1)^(b+1) := by
  induction h with
  | refl => exact Nat.le_of_eq (Nat.mul_comm _ _)
  | @step j le ih =>
    have hj := Nat.lt_of_lt_of_le hb le
    change (j+1+1)^(j+1+1) * b^(b+1) ≤ (j+1)^(j+1+1) * (b+1)^(b+1)
    apply Nat.le_of_mul_le_mul_right (c := j^(j+1) * (j+1)^(j+1)) _
      (Nat.mul_pos (Nat.pow_pos hj) (Nat.pow_pos (Nat.succ_pos _)))
    refine Nat.le_trans (Nat.le_of_eq ?_)
      (Nat.le_trans (Nat.mul_le_mul ih (upper_step hj)) (Nat.le_of_eq ?_)) <;> ac_rfl

theorem euler_cross {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    (a+1)^a * b^(b+1) ≤ a^a * (b+1)^(b+1) := by
  rcases Nat.le_or_ge a b with ab|ba
  · rw [Nat.pow_succ b b,Nat.pow_succ (b+1) b,← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_le_mul (QueensShift.euler_mono ha ab) (Nat.le_succ b)
  apply Nat.le_of_mul_le_mul_right _ ha
  calc
    _ ≤ ((a+1)^a * b^(b+1)) * (a+1) := Nat.mul_le_mul_left _ (Nat.le_succ a)
    _ = (a+1)^(a+1) * b^(b+1) := by rw [Nat.pow_succ (a+1) a]; ac_rfl
    _ ≤ a^(a+1) * (b+1)^(b+1) := euler_anti hb ba
    _ = _ := by rw [Nat.pow_succ a a]; ac_rfl

#print axioms euler_cross
end QueensGrid
