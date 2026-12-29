import AzumaRatio
import Scale

/-! Elementary bounds for choosing a simultaneous drift and concentration
budget at large k. No asymptotic approximation is used. -/

namespace QueensSwitch
open QueensAzuma QueensGrowth

variable {k n C : Nat}

private theorem quartic_step (m : Nat) (large : 128 ≤ m) :
    (m+1+2)^4 ≤ 2 * (m+2)^4 := by
  apply Nat.le_of_mul_le_mul_left (c := 8^4) _ (by decide)
  rw [← Nat.mul_pow,← Nat.mul_assoc (8^4) 2]
  refine Nat.le_trans (Nat.pow_le_pow_left (show 8*(m+1+2) ≤ 9*(m+2) by omega) 4) ?_
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_right _ (by decide)

theorem quartic_log {m : Nat} (large : 128 ≤ m) : 5184*(m+2)^4 ≤ 2^m := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le large
  induction d with
  | zero => decide
  | succ d ih =>
    rw [← Nat.add_assoc,Nat.pow_succ _ (128+d)]
    refine Nat.le_trans (Nat.mul_le_mul_left 5184 (quartic_step (128+d) (by omega))) ?_
    rw [Nat.mul_left_comm 5184,Nat.mul_comm (2^(128+d))]
    exact Nat.mul_le_mul_left _ (ih (by omega))

theorem width_quartic (large : 2^128 ≤ k) : 5184*(width k)^4 ≤ k := by
  have nz : k ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) large)
  exact Nat.le_trans (quartic_log ((Nat.le_log2 nz).mpr large)) (Nat.log2_self_le nz)

theorem loss_budget (large : 2^128 ≤ k) :
    2*18 < loss k ∧ 2*k*((2*18)*(2*18)) ≤ loss k * loss k := by
  let W := width k * width k
  have pos : 0 < W := Nat.mul_pos (by unfold width; omega) (by unfold width; omega)
  have le : 5184*W ≤ loss k := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    unfold W
    simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc] using width_quartic large
  have wl : W ≤ loss k := by omega
  have l : k < (loss k + 1) * W :=
    (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (loss k))
  rw [Nat.succ_mul] at l
  have lt : k ≤ 2 * (loss k * W) := by
    have m := Nat.le_mul_of_pos_left W (show 0 < loss k by omega)
    omega
  refine ⟨by omega,?_⟩
  have num : 2*k*((2*18)*(2*18)) = 2592*k := by
    rw [Nat.mul_right_comm]
  rw [num]
  refine Nat.le_trans (Nat.mul_le_mul_left 2592 lt) ?_
  rw [← Nat.mul_assoc 2592 2,Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ le

private theorem decay_batch {s : Nat} (pos : 0 < k) (small : C ≤ k) (room : 2*s*C ≤ k) :
    k^s ≤ 2*(k-C)^s := by
  have b := power_upper (k-C) C s
  rw [Nat.sub_add_cancel small] at b
  have a := Nat.mul_le_mul_right (k^s) room
  rw [Nat.mul_assoc 2 s,Nat.mul_assoc 2 (s*C)] at a
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_left_comm k 2]
  omega

/-- Uniform survival of at least a constant fraction over k steps. -/
theorem survival (large : 4*(C+1) ≤ k) (hn : n ≤ k) :
    k^n ≤ 2^(4*(C+1)) * (k-C)^n := by
  let s := k/(2*(C+1))
  let h := 4*(C+1)
  have pos : 0 < k := by omega
  have len : n ≤ s*h := by
    have v : k - 2*(C+1) < s*(2*(C+1)) := Nat.lt_div_mul_self (by omega) (by omega)
    unfold h
    rw [show 4*(C+1) = 2*(C+1)+2*(C+1) by omega,Nat.mul_add]
    omega
  have cap : 2*s*C ≤ k := by
    rw [Nat.mul_comm 2 s,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left s (show 2*C ≤ 2*(C+1) by omega))
      (Nat.div_mul_le_self k _)
  have u := Nat.pow_le_pow_left (decay_batch pos (by omega) cap) h
  rw [Nat.mul_pow 2,← Nat.pow_mul,← Nat.pow_mul] at u
  apply Nat.le_of_mul_le_mul_right (c := (k-C)^(s*h)) _ (Nat.pow_pos (by omega))
  refine Nat.le_trans (power_cross (Nat.sub_le _ _) len) ?_
  refine Nat.le_trans (Nat.mul_le_mul_right _ u) ?_
  unfold h s
  exact Nat.le_of_eq (by ac_rfl)

end QueensSwitch
