import WeightEnergy
import EulerCross
import RatioMonotone

/-!
# Cancellation of the deterministic time factors

The Euler correction pays for the ratio of the truncated power to the falling
factorial.  A factor of two per eight indices pays for the width correction,
and another such factor pays for the tail.
-/
namespace QueensGreedy
open QueensPerm QueensGrowth QueensShift QueensGrid

variable {k b m : Nat}

private theorem factorial_pair (s t : Nat) : fact s * fact t ≤ fact (s+t) := by
  induction s with
  | zero => simp [fact]
  | succ s ih =>
    rw [fact, Nat.succ_add, fact, Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) ih

private theorem fact_below_falling {s : Nat} (hs : s ≤ k) : fact s ≤ falling k s := by
  apply Nat.le_of_mul_le_mul_right _ (fact_pos (k-s))
  rw [falling_fact hs]
  simpa only [Nat.add_sub_of_le hs] using factorial_pair s (k-s)

private theorem euler_factorial (hb : 0 < b) (hk : 0 < k) :
    k^k * (b^(b+1))^k ≤ fact k * ((b+1)^(b+1))^k := by
  have e := Nat.pow_le_pow_left (euler_cross hk hb) k
  rw [Nat.mul_pow, Nat.mul_pow] at e
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := k) (Nat.pow_pos (n := k) hk))
  calc
    _ = ((k^k)^k * k^k) * (b^(b+1))^k := by ac_rfl
    _ ≤ (((k+1)^k)^k * fact k) * (b^(b+1))^k :=
      Nat.mul_le_mul_right _ (ratio_end (Nat.le_refl k))
    _ = (((k+1)^k)^k * (b^(b+1))^k) * fact k := by ac_rfl
    _ ≤ ((k^k)^k * ((b+1)^(b+1))^k) * fact k := Nat.mul_le_mul_right _ e
    _ = _ := by ac_rfl

private theorem time_factorial (hb : 0 < b) (hk : 0 < k) :
    fact (steps k) * k^(steps k) * (b^(b+1))^k ≤
      (falling k (steps k))^2 * ((b+1)^(b+1))^k := by
  have h := step_sum k
  have hs : steps k ≤ k := by omega
  have rest : fact (k-steps k) ≤ k^loss k := by
    rw [show k-steps k = loss k by omega]
    exact Nat.le_trans (fact_power _) (Nat.pow_le_pow_left (by omega) _)
  have main : k^(steps k) * (b^(b+1))^k ≤ falling k (steps k) * ((b+1)^(b+1))^k := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := loss k) hk)
    rw [Nat.mul_right_comm, ← Nat.pow_add, h]
    refine Nat.le_trans (euler_factorial hb hk) ?_
    rw [← falling_fact hs, Nat.mul_right_comm (falling _ _) _ (k^loss k)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ rest)
  rw [Nat.pow_two, Nat.mul_assoc, Nat.mul_assoc]
  exact Nat.mul_le_mul (fact_below_falling hs) main

private theorem shorten {a r s K : Nat} (ha : 0 < a) (h : (a+1)^s ≤ K * a^s)
    (hrs : r ≤ s) : (a+1)^r ≤ K * a^r := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := s-r) ha)
  calc
    _ ≤ (a+1)^r * (a+1)^(s-r) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
    _ = (a+1)^s := by rw [← Nat.pow_add, Nat.add_sub_of_le hrs]
    _ ≤ K * a^s := h
    _ = _ := by rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hrs]

private theorem time_width (hk : 72 ≤ k) (hw : 192*m+2 ≤ width k) :
    (width k ^ steps k)^(8*m) ≤ 2^(k/8) * ((width k-1)^steps k)^(8*m) := by
  have bound := Nat.pow_le_pow_left
    (doubling (n := 9*(8*m)) (L := width k-1) (by omega)) (k/8)
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at bound
  have hs := step_sum k
  have cmp : steps k * (8*m) ≤ 9*(8*m)*(k/8) := by
    rw [Nat.mul_right_comm 9]
    exact Nat.mul_le_mul_right _ (by omega)
  have good := shorten (by omega) bound cmp
  rw [Nat.sub_add_cancel (by omega), Nat.pow_mul, Nat.pow_mul (width k-1)] at good
  exact good

private theorem time_tail (hw : 192*m+2 ≤ width k) :
    (((2*k)^3)^(loss k))^(8*m) ≤ 2^(k/8) := by
  have edge : 2*k ≤ 2^width k := by
    have p := Nat.lt_log2_self (n := k)
    unfold width
    rw [Nat.pow_succ]
    omega
  calc
    _ ≤ (((2^width k)^3)^(loss k))^(8*m) :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left edge _) _) _
    _ ≤ _ := by
      rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr
      calc
        _ = loss k * (width k * (192*m)) := by
          rw [show (192:Nat) = 3*8*8 by rfl]
          ac_rfl
        _ ≤ loss k * (width k * width k) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
        _ ≤ k := Nat.div_mul_le_self _ _

theorem time_cancel (hb : 0 < b) (hm : 0 < m) (large : 2^(192*m) ≤ k) :
    (fact (steps k) * k^(steps k) * (width k)^(steps k) * (b^(b+1))^k *
        ((2*k)^3)^(loss k))^(8*m) ≤
      2^(k/4) * ((falling k (steps k))^2 * (width k-1)^(steps k) *
        ((b+1)^(b+1))^k)^(8*m) := by
  have hk : 72 ≤ k := Nat.le_trans (Nat.le_trans (show 72 ≤ 2^7 by decide)
    (Nat.pow_le_pow_right (by decide) (by omega))) large
  have hw : 192*m+2 ≤ width k := Nat.add_le_add_right ((Nat.le_log2 (by omega)).mpr large) _
  have main := Nat.pow_le_pow_left (time_factorial hb (by omega : 0 < k)) (8*m)
  have bound := Nat.mul_le_mul main (Nat.mul_le_mul (time_width hk hw) (time_tail hw))
  have two : 2^(k/8) * 2^(k/8) ≤ 2^(k/4) := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans bound
    (Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_right _ two))) <;>
    simp only [Nat.mul_pow] <;> ac_rfl

#print axioms time_cancel
end QueensGreedy
