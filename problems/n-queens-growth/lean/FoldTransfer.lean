import GridBand

/-!
# From a strict grid test to the folded moment inequality

Keep the first s copies of the left test factor and split the right
product at s. The excess copies of the right factor enter the boundary
cost. The constant 128 from folding equals twice the cube of four.
-/
namespace QueensFold
open QueensGrid

variable {k N D x y z b s J : Nat} {X : Matrix}

private theorem truncate_test (hx : 0 < x) (hN : 0 < N) (fit : s ≤ N*D)
    (rich : RichGrid N D X x y b) :
    batch N D X * (((b+1)^(b+1))^3 * (x*N))^s ≤
      (D^3 * ((b^(b+1))^3*y))^s * (D^3 * ((b^(b+1))^3*y))^(N*D-s) := by
  rw [← Nat.pow_add,Nat.add_sub_of_le fit,Nat.mul_pow (D^3),← Nat.pow_mul D]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ?_ fit))
    (Nat.le_of_lt rich)
  exact Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (Nat.succ_pos _))) (Nat.mul_pos hx hN)

private theorem transfer_core {A B H L a r : Nat}
    (ha : 0 < a) (grid : L * (A*a)^s ≤ (D^3 * (B*y))^s * (D^3 * (B*y))^r)
    (raw : J ≤ 128^s * L * H^r)
    (gap : (z*y*(k*(4*D))^3)^s * (H * (D^3 * (B*y)))^r ≤ (a*s^3)^s) :
    (z*A)^s * k^(3*s) * J ≤ (2*B)^s * s^(3*s) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=s) ha)
  calc
    _ ≤ (z*A)^s * k^(3*s) * (128^s * L * H^r) * a^s :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ raw)
    _ = (z*k^3*128)^s * H^r * (L * (A*a)^s) := by
      rw [Nat.pow_mul k]
      simp only [Nat.mul_pow]
      ac_rfl
    _ ≤ (z*k^3*128)^s * H^r * ((D^3 * (B*y))^s * (D^3 * (B*y))^r) :=
      Nat.mul_le_mul_left _ grid
    _ = (2*B)^s * ((z*y*(k*(4*D))^3)^s * (H * (D^3 * (B*y)))^r) := by
      rw [show (128:Nat) = 2*4^3 by rfl]
      simp only [Nat.mul_pow]
      ac_rfl
    _ ≤ (2*B)^s * (a*s^3)^s := Nat.mul_le_mul_left _ gap
    _ = _ := by rw [Nat.mul_pow a,Nat.pow_mul s]; ac_rfl

theorem rich_transfer (hx : 0<x) (hN : 0<N) (fit : s ≤ N*D)
    (rich : RichGrid N D X x y b)
    (raw : J ≤ 128^s * batch N D X * (4^4 * (16*D)^2)^(N*D-s))
    (gap : (z*y*(k*(4*D))^3)^s *
      ((4^4 * (16*D)^2) * (D^3 * ((b^(b+1))^3*y)))^(N*D-s) ≤ (x*N*s^3)^s) :
    (z*((b+1)^(b+1))^3)^s * k^(3*s) * J ≤ (2*(b^(b+1))^3)^s * s^(3*s) :=
  transfer_core (Nat.mul_pos hx hN) (truncate_test hx hN fit rich) raw gap

#print axioms rich_transfer
end QueensFold
