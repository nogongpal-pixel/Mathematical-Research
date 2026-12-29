import Unconditional
import Euler

/-! Factorial-ratio bounds for the explicit uniform upper bound.
Using R(n) = n^n/n!, we have R(3k)^5/R(2k)^3 ≥
((b+1)^b/b^b)^(9k-2b) for 0 < b ≤ 2k. -/
namespace QueensUpper
open QueensGrowth QueensShift QueensPerm
variable {b k d : Nat} {c : Int}

theorem ratio (hb : 0 < b) (hk : b ≤ 2*k) :
    ((b+1)^b)^(9*k-2*b) * ((2*k)^(2*k))^3 * (fact (3*k))^5 ≤
      (b^b)^(9*k-2*b) * penalty k := by
  have h := Nat.mul_le_mul
    (Nat.pow_le_pow_left (fact_ratio (n := 3*k) hb hk (by omega)) 3)
    (Nat.pow_le_pow_left (fact_start (n := 3*k) hb (by omega)) 2)
  let X := (b+1)^b
  let Y := b^b
  let F := fact (2*k)
  let J := fact (3*k)
  let G := (2*k)^(2*k)
  let H := (3*k)^(3*k)
  change (X^(3*k-2*k)*G*J)^3 * (X^(3*k-b)*J)^2 ≤
    (Y^(3*k-2*k)*H*F)^3 * (Y^(3*k-b)*H)^2 at h
  change X^(9*k-2*b)*G^3*J^5 ≤ Y^(9*k-2*b)*(F^3*H^5)
  rw [show 9*k-2*b = (3*k-2*k)*3 + (3*k-b)*2 by omega, Nat.pow_add X, Nat.pow_add Y,
    Nat.pow_mul X, Nat.pow_mul Y, Nat.pow_mul X (3*k-b), Nat.pow_mul Y (3*k-b),
    show 5 = 3+2 by decide,Nat.pow_add J,Nat.pow_add H]
  rw [Nat.mul_pow, Nat.mul_pow (X^_),
      Nat.mul_pow (X^(3*k-b)), Nat.mul_pow (Y^_*H),
      Nat.mul_pow (Y^_), Nat.mul_pow (Y^(3*k-b))] at h
  refine Nat.le_trans ?_ (Nat.le_trans h ?_) <;> exact Nat.le_of_eq (by ac_rfl)

theorem normalize_cap (k : Nat) :
    cap k = ((16*k)^k)^3 * (((2*k)^(2*k))^3 * (fact (3*k))^5) := by
  have eq : (4*k)^(3*k) = (16*k)^k * (2*k)^(2*k) := by
    rw [Nat.pow_mul, Nat.pow_mul (2*k), ← Nat.mul_pow]
    apply congrArg (fun v => v^k)
    rw [Nat.pow_succ, Nat.pow_two, Nat.pow_two, show (16:Nat) = 4*4 by decide,
      show (4:Nat) = 2*2 by decide]
    ac_rfl
  rw [cap, eq, Nat.mul_pow, Nat.mul_assoc]

theorem ratio_cap (hb : 0 < b) (hk : b ≤ 2*k) :
    ((b+1)^b)^(9*k-2*b) * cap k ≤
      (b^b)^(9*k-2*b) * ((16*k)^k)^3 * penalty k := by
  rw [normalize_cap, Nat.mul_left_comm, Nat.mul_comm ((b^b)^_),
    Nat.mul_assoc (((16*k)^k)^3)]
  have h := ratio hb hk
  rw [Nat.mul_assoc] at h
  exact Nat.mul_le_mul_left _ h

end QueensUpper
