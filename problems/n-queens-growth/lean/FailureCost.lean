import EntropySplit
import Scale

/-! The explicit exponent budget for conditioning. With at most
(2k+1)^(2k) failed outcomes and failure probability at most
1/(floor(log₂ k)+2)², half of the 2^k slack pays for conditioning when
the exponent d satisfies 8d ≤ floor(log₂ k). -/

namespace QueensGrowth

variable {k m s f : Nat}

theorem failure_quarter (rare : f * (width k * width k) ≤ s + f) : 4*f ≤ s+f := by
  have h : 2 ≤ width k := by unfold width; omega
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left f (Nat.mul_le_mul h h)) rare

private theorem conditioning_exponent (hk : 2^(64*m) ≤ k)
    (rare : f * (width k * width k) ≤ s + f) :
    k/2 * s + ((s+f) + width k * (2*k) * f) * (8*m) ≤ k*s := by
  have hk' : 64*m ≤ k := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) hk
  have nz : k ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hk)
  have hw : 64*m ≤ width k :=
    Nat.le_trans ((Nat.le_log2 nz).mpr hk) (Nat.le_add_right _ _)
  have ha : 8*((s+f)*(8*m)) ≤ k*(s+f) := by
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ hk')
    rw [show (64:Nat) = 8*8 by rfl]; exact Nat.le_of_eq (by ac_rfl)
  have hb : 4*(width k * (2*k) * f * (8*m)) ≤ k*(s+f) := by
    calc
      _ = k * (f * (width k * (64*m))) := by
        rw [show (64:Nat) = 4*2*8 by rfl]; ac_rfl
      _ ≤ k * (f * (width k * width k)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw))
      _ ≤ _ := Nat.mul_le_mul_left k rare
  have hc : 3*(k*(s+f)) ≤ 4*(k*s) := by
    rw [Nat.mul_left_comm 3 k,Nat.mul_left_comm 4 k]
    exact Nat.mul_le_mul_left k (by have := failure_quarter rare; omega)
  have hd : 2*(k/2*s) ≤ k*s := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right s (by omega)
  rw [Nat.add_mul (s+f)]
  omega

theorem conditioning_budget {s f : List Nat} (hk : 2^(64*m) ≤ k)
    (few : f.length ≤ (2*k+1)^(2*k))
    (rare : f.sum * (width k * width k) ≤ s.sum + f.sum) (u : Nat) :
    (2^(k/2)*u)^s.sum * failureCost s f ^ (8*m) ≤ (2^k*u)^s.sum := by
  have h : 2*k+1 ≤ 2^width k := by
    have p := Nat.lt_log2_self (n := k)
    unfold width
    rw [Nat.pow_succ]
    omega
  have cost : failureCost s f ≤ 2^((s.sum+f.sum) + width k * (2*k) * f.sum) := by
    rw [Nat.pow_add,Nat.pow_mul,Nat.pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.le_trans few (Nat.pow_le_pow_left h _)) _)
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_right_comm]
  apply Nat.mul_le_mul_right
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cost _)) ?_
  rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (conditioning_exponent hk rare)

#print axioms conditioning_budget
end QueensGrowth
