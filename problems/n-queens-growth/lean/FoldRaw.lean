import FoldLines
import FoldMoment
import FoldSlack

/-! The cost of folding is 128 per unit of retained mass. The remaining
factor depends only on the denominator and omitted mass. -/
namespace QueensFold
open QueensGrid QueensGeometry

theorem raw_bound {k N D C : Nat} {X : Matrix} {c : Int}
    (h : Crop k N D C X c) (hd : 0 < D) (cap : S k X c ≤ k*(4*D)) :
    rawCell k X c * rawSlack k D X c ≤
    128^(S k X c) * batch N D X * (4^4 * (16*D)^2)^(N*D-S k X c) := by
  have fit : k*(4*D) ≤ N*D := by
    rw [← Nat.mul_assoc,Nat.mul_comm k 4]
    exact Nat.mul_le_mul_right _ (by have := h.size; omega)
  have expo : 4*k*(4*D)-2*S k X c ≤ 2*S k X c + 4*(N*D-S k X c) := by
    rw [Nat.mul_assoc 4 k]
    omega
  have le := raw_slack h hd (fun _ h' => use_le h h')
  have bound := Nat.le_trans le (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 4) expo)))
  apply Nat.le_trans (Nat.mul_le_mul (raw_cell h) bound)
  rw [Nat.pow_add,Nat.pow_mul 4 2,Nat.pow_mul 4 4,Nat.pow_mul (16*D) 2,
    show 128 = 8 * 4^2 by decide,Nat.mul_pow 8,Nat.mul_pow (4^4),batch]
  exact Nat.le_of_eq (by ac_rfl)

#print axioms raw_bound
end QueensFold
