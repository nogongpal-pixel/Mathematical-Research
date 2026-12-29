import WidthPower

/-! Arithmetic for the field estimates after clearing denominators.
R is the number k-i of remaining choices. All comparisons are exact,
including the rounding at the stopping horizon. -/

namespace QueensGreedy
open QueensGrowth (steps width loss step_sum)

structure FieldScale (W k R M L B : Nat) : Prop where
  hw : 2 ≤ W
  hk : 0 < k
  hr : 0 < R
  small : R ≤ k
  reach : k ≤ R*W^2
  hl : 0 < L
  wide : 512*L ≤ W^2
  scale : k*B = 64*L*W^4*M

variable {W k i R M L B E Z A : Nat}

theorem field_reach (hi : i < steps k) : k ≤ (k-i)*(width k)^2 := by
  have pos : 0 < width k := by unfold width; omega
  have lt : k/(width k)^2 < k-i := by
    have step := step_sum k
    rw [Nat.pow_two]
    unfold loss at step
    omega
  exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul (Nat.pow_pos pos)).mp lt)

theorem FieldScale.error (h : FieldScale W k R M L B)
    (a : (B+E)*W^22 ≤ k*B) : 8*W^16*E ≤ M := by
  have p := Nat.lt_of_lt_of_le (by decide : 0 < 2) h.hw
  have t := Nat.le_trans (Nat.mul_le_mul_right (W^22) (Nat.le_add_left E B)) a
  apply Nat.le_of_mul_le_mul_right (c := W^6) _ (Nat.pow_pos p)
  calc
    _ = 8*(E*W^22) := by rw [show 22=16+6 by rfl, Nat.pow_add]; ac_rfl
    _ ≤ 8*(k*B) := Nat.mul_le_mul_left _ t
    _ = 512*L*(W^4*M) := by rw [h.scale, show 512=8*64 by rfl]; ac_rfl
    _ ≤ W^2*(W^4*M) := Nat.mul_le_mul_right _ h.wide
    _ = _ := by rw [show 6=2+4 by rfl, Nat.pow_add]; ac_rfl

theorem FieldScale.jump (h : FieldScale W k R M L B)
    (a : A*R^2 ≤ (12*L*k+28*R)*M) : A ≤ B := by
  have le := Nat.le_trans h.small (Nat.le_mul_of_pos_left k h.hl)
  have t : 12*L*k+28*R ≤ 64*L*k := by
    rw [Nat.mul_assoc 12, Nat.mul_assoc 64]
    omega
  apply Nat.le_of_mul_le_mul_right (c := k^2) _ (Nat.pow_pos h.hk)
  calc
    _ ≤ A*(R*W^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.reach _)
    _ = A*R^2*W^4 := by rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]
    _ ≤ ((12*L*k+28*R)*M)*W^4 := Nat.mul_le_mul_right _ a
    _ ≤ 64*L*k*M*W^4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ t)
    _ = (k*B)*k := by rw [h.scale]; ac_rfl
    _ = _ := by rw [Nat.pow_two]; ac_rfl

theorem FieldScale.drift (h : FieldScale W k R M L B)
    (a : A*R^2 ≤ Z*(24*E*R+452*L*M)) : A*R ≤ 24*(Z*(B+E)) := by
  have p := Nat.lt_of_lt_of_le (by decide : 0 < 2) h.hw
  have t : 64*L*M ≤ B*R := by
    apply Nat.le_of_mul_le_mul_right (c := W^2) _ (Nat.pow_pos p)
    calc
      _ ≤ 64*L*M*W^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p (by decide))
      _ = k*B := by rw [h.scale]; ac_rfl
      _ ≤ R*W^2*B := Nat.mul_le_mul_right _ h.reach
      _ = _ := by ac_rfl
  have u : 452*L*M ≤ 24*B*R := by
    rw [Nat.mul_assoc 64] at t
    rw [Nat.mul_assoc 452,Nat.mul_assoc 24]
    omega
  apply Nat.le_of_mul_le_mul_right _ h.hr
  calc
    _ = A*R^2 := by rw [Nat.pow_two,Nat.mul_assoc]
    _ ≤ Z*(24*E*R+452*L*M) := a
    _ ≤ Z*(24*E*R+24*B*R) := Nat.mul_le_mul_left _ (Nat.add_le_add_left u _)
    _ = _ := by rw [← Nat.add_mul, ← Nat.mul_add, Nat.add_comm E B]; ac_rfl

#print axioms FieldScale.error
#print axioms FieldScale.jump
#print axioms FieldScale.drift
end QueensGreedy
