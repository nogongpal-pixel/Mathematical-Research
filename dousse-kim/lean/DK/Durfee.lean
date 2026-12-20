import DK.Pos

/-! Finite telescoping form of the Prellberg–Stanton Durfee dissection. -/
noncomputable section
namespace DK
open Finset

def block (n a m : ℕ) : R :=
  q^(2*m*(a+m)) * gauss (n+m-1) (2*m) * recip a m +
  q^((2*m+1)*(a+m)) * gauss (n+m) (2*m+1) * recip a (m+1)

private def lowerRow (n m : ℕ) : R :=
  if m = 0 then 0 else gauss (n+m-1) (2*m-1)

private def edge (n a m : ℕ) : R :=
  q^(2*m*(a+m)) * lowerRow n m * recip a (m+1)

private theorem gauss_over {n k : ℕ} (h : n < k) : gauss n k = 0 := by
  induction n generalizing k with
  | zero => simp [gauss, Nat.ne_of_gt h]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [gauss, ih (show n < k+1 by omega), ih (show n < k by omega),
        mul_zero, zero_add]

private theorem edge_end (n a : ℕ) : edge n a (n+1) = 0 := by
  rw [edge, lowerRow, if_neg (Nat.succ_ne_zero _),
    gauss_over (show n+(n+1)-1 < 2*(n+1)-1 by omega), mul_zero, zero_mul]

private theorem block_end {n : ℕ} (hn : 0 < n) (a : ℕ) : block n a n = 0 := by
  rw [block, gauss_over (show n+n-1 < 2*n by omega),
    gauss_over (show n+n < 2*n+1 by omega), mul_zero, zero_mul, mul_zero, zero_mul, zero_add]

private theorem split_recip (a m : ℕ) : geom a * recip (a+1) m = recip a (m+1) := by
  simp [recip, prod_range_succ', Nat.add_right_comm a 1, ← Nat.add_assoc, mul_comm]

private theorem recip_extend {a : ℕ} (ha : 0 < a) (m : ℕ) :
    recip a m = (1-q^(a+m)) * recip a (m+1) := by
  rw [recip, recip, prod_range_succ, mul_left_comm, geom_cancel (show 0 < a+m by omega), mul_one]

private theorem pascal_lower (n m : ℕ) :
    gauss (n+m) (2*m) = q^(2*m) * gauss (n+m-1) (2*m) + lowerRow n m := by
  cases m with
  | zero =>
    have g0 (k : ℕ) : gauss k 0 = 1 := by cases k <;> rfl
    simp [g0, lowerRow]
  | succ m =>
    simp [Nat.mul_succ, ← Nat.add_assoc, gauss, lowerRow]

private theorem block_step (n : ℕ) {a : ℕ} (ha : 0 < a) (m : ℕ) :
    block (n+1) a m - geom a * block n (a+1) m = edge n a m - edge n a (m+1) := by
  rw [block, block, edge, edge, mul_add (geom a), mul_left_comm (geom a) _ (recip _ _),
    split_recip, mul_left_comm (geom a) _ (recip _ _), split_recip]
  rw [Nat.add_right_comm n 1 m, Nat.add_sub_cancel, gauss, pascal_lower n,
    lowerRow.eq_1 n (m+1), if_neg (Nat.succ_ne_zero _), ← Nat.add_assoc n m 1,
    Nat.add_sub_cancel, Nat.mul_add 2 m 1, Nat.mul_one, show 2*m+2-1=2*m+1 by omega,
    recip_extend ha m, recip_extend ha (m+1)]
  ring

theorem durfee {n a : ℕ} (hn : 0 < n) (ha : 0 < a) :
    recip a n = ∑ m ∈ Finset.range n, block n a m := by
  induction n, hn using Nat.le_induction generalizing a with
  | base =>
    simp [block, gauss, recip]
    simpa [sub_mul, sub_eq_iff_eq_add] using geom_cancel ha
  | succ n hn ih =>
    have h := sum_congr (s₁ := range (n+1)) rfl (fun m _ => block_step n ha m)
    rw [sum_range_sub' (edge n a), edge_end, sum_sub_distrib, ← mul_sum,
      sum_range_succ (fun i => block n (a+1) i), block_end hn, add_zero,
      ← ih (Nat.succ_pos a), split_recip] at h
    simpa [edge, lowerRow, sub_eq_zero, eq_comm] using h

end DK
