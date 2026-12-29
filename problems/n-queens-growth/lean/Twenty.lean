import Scale
import Entropy

/-!
# An explicit exponential saving

For b = 512 the cube of (1+1/b)^b exceeds 20 by a factor of at least
1025/1024. A 2048th power turns that gap into a factor of four. The
constant loss from discarding b triples of exponents is then harmless for
all sufficiently large k. The two small numerical comparisons are checked
by kernel reduction, and every larger power is handled symbolically.
-/
namespace QueensShift
open QueensGrowth
set_option exponentiation.threshold 2048

private theorem cube_gap {R S : Nat}
    (gap : 20*1025 * S^3 ≤ 1024 * R^3) :
    4 * ((20*S^3)^2048) ≤ (R^3)^2048 := by
  have twice : 2 * (20*S^3)^1024 ≤ (R^3)^1024 := by
    have h : 2 * (1024:Nat)^1024 ≤ 1025^1024 := by decide +kernel
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a := 1024) (n := 1024) (by decide))
    calc
      _ = (2*1024^1024) * (20*S^3)^1024 := by rw [← Nat.mul_assoc, Nat.mul_comm (1024^1024)]
      _ ≤ 1025^1024 * (20*S^3)^1024 := Nat.mul_le_mul_right _ h
      _ = (20*1025*S^3)^1024 := by rw [← Nat.mul_pow, Nat.mul_left_comm 1025, ← Nat.mul_assoc 20 1025]
      _ ≤ (1024*R^3)^1024 := Nat.pow_le_pow_left gap _
      _ = _ := Nat.mul_pow _ _ _
  have h := Nat.pow_le_pow_left twice 2
  rw [Nat.mul_pow, ← Nat.pow_mul (20*S^3), ← Nat.pow_mul (R^3)] at h
  exact h

private theorem cover_loss {k b n : Nat} (size : n+b = 3*k) (large : 10242*b ≤ 3*k) :
    (2^k)^3 * (20^b)^2048 ≤ 4^n := by
  rw [← Nat.pow_mul,← Nat.pow_mul]
  calc
    _ ≤ 2^(k*3) * (2^5)^(b*2048) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ ≤ _ := by
      rw [← Nat.pow_mul,← Nat.pow_add,show (4:Nat) = 2^2 by rfl,← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem saving {R S b k : Nat} (le : S ≤ R)
    (gap : 20*1025 * S^3 ≤ 1024 * R^3) (large : 10242*b ≤ 3*k) :
    (2^k)^3 * ((20^k)^3)^2048 * (S^(9*k-2*b))^2048 ≤ (R^(9*k-2*b))^2048 := by
  let n := 3*k-b
  have size : n+b = 3*k := by unfold n; omega
  have exp : 9*k-2*b = 3*n+b := by omega
  have saving := Nat.pow_le_pow_left (cube_gap gap) n
  rw [Nat.mul_pow] at saving
  calc
    _ = ((2^k)^3 * (20^b)^2048) * ((20*S^3)^2048)^n * (S^b)^2048 := by
      rw [← Nat.pow_mul 20 k,show k*3 = n+b by omega,exp,Nat.pow_add 20,Nat.pow_add S,
          Nat.pow_mul S 3,Nat.mul_pow (20^n),Nat.mul_pow ((S^3)^n),
          Nat.mul_pow 20, Nat.mul_pow (20^2048),pow_flip 20 n,pow_flip (S^3) n]
      ac_rfl
    _ ≤ ((R^3)^2048)^n * (R^b)^2048 :=
      Nat.mul_le_mul (Nat.le_trans (Nat.mul_le_mul_right _ (cover_loss size large)) saving)
        (Nat.pow_le_pow_left (Nat.pow_le_pow_left le _) _)
    _ = _ := by rw [pow_flip (R^3),← Nat.mul_pow,← Nat.pow_mul,← Nat.pow_add,← exp]

theorem twenty : ∃ b d : Nat, 0 < b ∧ 0 < d ∧ ∃ N : Nat, ∀ k ≥ N,
    (2^k)^3 * ((20^k)^3)^d * ((b^b)^(9*k-2*b))^d ≤ (((b+1)^b)^(9*k-2*b))^d := by
  have gap : 20*1025 * ((512:Nat)^512)^3 ≤ 1024 * ((512+1)^512)^3 := by decide +kernel
  refine ⟨512,2048,by decide,by decide,3414*512,?_⟩
  intro k hk
  exact saving (Nat.pow_le_pow_left (Nat.le_succ 512) _) gap (by omega)

#print axioms twenty
end QueensShift
