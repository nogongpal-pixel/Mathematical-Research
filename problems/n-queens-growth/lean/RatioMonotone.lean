import Euler
import Envelope

/-! Exact control of the factorial term shared by the ordinary
and quarter-turn problems. No limiting version of Stirling is used. -/
namespace QueensShift
open QueensPerm QueensGrowth

/-- The mean growth of n^n/n! is bounded by the last successive ratio. -/
theorem ratio_end {b n : Nat} (hn : n ≤ b) :
    (b^b)^n * n^n ≤ ((b+1)^b)^n * fact n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have h : (n+1)^n * b^b ≤ n^n * (b+1)^b := by
      cases n with
      | zero => simp; exact Nat.pow_le_pow_left (Nat.le_succ _) _
      | succ n => exact euler_mono (Nat.succ_pos _) (by omega)
    have both := Nat.mul_le_mul_left (n+1) (Nat.mul_le_mul (ih (by omega)) h)
    apply Nat.le_of_mul_le_mul_right (c := n^n) _ (by cases n with
      | zero => exact Nat.zero_lt_one
      | succ n => exact Nat.pow_pos (Nat.succ_pos _))
    rw [Nat.pow_succ (b^b), Nat.pow_succ (n+1), Nat.pow_succ ((b+1)^b), fact]
    refine Nat.le_trans ?_ (Nat.le_trans both ?_) <;> exact Nat.le_of_eq (by ac_rfl)

/-- R(2k)^3 ≤ R(3k)^2 where R(j) = j^j/j!. -/
theorem ratio_23 {k : Nat} (hk : 0 < k) :
    ((2*k)^(2*k))^3 * fact (3*k)^2 ≤ ((3*k)^(3*k))^2 * fact (2*k)^3 := by
  have pos : 0 < 2*k := by omega
  have h := fact_ratio (s := 2*k) (n := 3*k) pos (by omega) (by omega)
  rw [show 3*k-2*k = k by omega] at h
  have a := ratio_end (Nat.le_refl (2*k))
  rw [Nat.mul_comm 2 k] at * -- use the same indexing in all factors
  have b := Nat.mul_le_mul a (Nat.pow_le_pow_left h 2)
  let X := (k*2)^(k*2)
  let Y := (k*2+1)^(k*2)
  let J := fact (3*k)
  let F := fact (k*2)
  let H := (3*k)^(3*k)
  change X^(k*2) * X * (Y^k * X * J)^2 ≤ Y^(k*2) * F * (X^k * H * F)^2 at b
  rw [Nat.mul_pow, Nat.mul_pow (Y^k), Nat.mul_pow (X^k * H), Nat.mul_pow (X^k),
    ← Nat.pow_mul Y, ← Nat.pow_mul X] at b
  apply Nat.le_of_mul_le_mul_right (c := X^(k*2) * Y^(k*2)) _
    (Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by omega))) (Nat.pow_pos (Nat.pow_pos (Nat.succ_pos _))))
  change X^3 * J^2 * _ ≤ H^2 * F^3 * _
  rw [Nat.pow_succ X 2, Nat.pow_succ F 2]
  refine Nat.le_trans ?_ (Nat.le_trans b ?_) <;> exact Nat.le_of_eq (by ac_rfl)

end QueensShift
