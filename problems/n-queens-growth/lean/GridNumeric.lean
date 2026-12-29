import GridTheorem
import TightGrid
import EulerCross

/-!
# A numerical upper bound from the grid cut

One can substitute any positive r in 4 / (1+1/r)^(3r).
All the comparisons here are inequalities between natural numbers.
-/
namespace QueensGrid
open QueensGrowth
variable {r b x y : Nat}

theorem covers_euler (hr : 0 < r) :
    Covers (4*(r^r)^3) (((r+1)^r)^3) := by
  intro n hn D hD X ok t lo hi b hb
  have e := Nat.pow_le_pow_left (euler_cross hr hb) 3
  rw [Nat.mul_pow,Nat.mul_pow] at e
  refine Nat.le_trans (Nat.mul_le_mul_right _ (tight_entropy hn hD ok lo hi)) ?_
  rw [Nat.mul_assoc,← Nat.mul_pow]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  rw [Nat.pow_mul,Nat.pow_mul ( (b+1)^(b+1)) 3,← Nat.mul_pow _ _ n,← Nat.mul_pow _ _ n,← Nat.mul_pow _ _ n]
  apply Nat.pow_le_pow_left
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Nat.mul_le_mul_left (4*n) e)
    (Nat.le_of_eq ?_)) <;> ac_rfl

theorem euler_above (hr : 0 < r) (hy : 0 < y)
    (h : 4*(r^r)^3 * y < x * ((r+1)^r)^3) : Above x y :=
  ⟨Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) h),hy,_ ,_,
    Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos hr)),
    Nat.pow_pos (Nat.pow_pos (Nat.succ_pos _)),h,covers_euler hr⟩

set_option exponentiation.threshold 10000 in
theorem numeric_above : Above 249 1250 := by
  apply euler_above (r := 8192) (by decide) (by decide)
  decide +kernel

theorem numeric_upper {c : Int} (hc : c=0 ∨ c=1) :
    Eventually fun k =>
      let n := orderNat k c
      1250^k * total n ≤ (249*n)^k ∧
      2500^k * (total n / 2^k) ≤ (249*n)^k := by
  obtain ⟨N,up⟩ := (upper_both hc).1 249 1250 numeric_above
  refine ⟨N,fun k hk => ⟨up k hk,?_⟩⟩
  have e : total (orderNat k c) = A k c := by
    apply total_admissible hc
    unfold orderNat QueensGeometry.order
    omega
  have h := up k hk
  dsimp only at h ⊢
  rw [e] at h ⊢
  rw [exact_scaled,show (2500:Nat) = 1250*2 by decide,Nat.mul_pow,Nat.mul_assoc,← factor]
  exact h

#print axioms numeric_upper
end QueensGrid
