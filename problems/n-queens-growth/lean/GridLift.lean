import GridMoment

/-!
# From the fractional matching to an ordinary fractional queens board

`lifted_admissible` verifies all row, column and diagonal constraints.
`lifted_moment` evaluates the product for cells and the two signed slack
families, using t = 4k. For even order the two outermost signed labels
in each family correspond to empty diagonals.
-/
namespace QueensGrid
open QueensPadding QueensUpper

private theorem center_factor {c : Int} (hc : c=0 ∨ c=1) (N : Nat) :
    centerCell N c * (centerLine N c * centerLine N c) =
      (2*N)^((1+c.toNat)*(2*N)) := by
  rcases hc with rfl|rfl
  · simp [centerCell,centerLine]
  · simp only [centerCell,centerLine,show ¬(1:Int)=0 by decide,if_false,Nat.one_mul]
    rw [← Nat.pow_add,show 2*N+2*N = (1+(1:Int).toNat)*(2*N) by change 2*N+2*N=2*(2*N); omega]

private theorem signs (k N S : Nat) :
    ((2^(N*(2*k)))^2 * S^2)^2 * ((2^(N*(2*k)))^2 * S^2)^2 = 2^(16*k*N) * S^8 := by
  rw [← Nat.pow_two,← Nat.pow_mul,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul]
  rw [show N*(2*k)*(2*(2*2)) = 16*k*N by
    rw [show 16 = 2*(2*(2*2)) by rfl]
    ac_rfl]

private theorem combine (k N R S : Nat) {c : Int} (hc : c=0 ∨ c=1) :
    (R^8 * centerCell N c) *
    ((((2^(N*(2*k)))^2 * S^2)^2 * centerLine N c) *
      (((2^(N*(2*k)))^2 * S^2)^2 * centerLine N c)) =
      (R*S)^8 * (2^(16*k*N) * (2*N)^((1+c.toNat)*(2*N))) := by
  rw [Nat.mul_mul_mul_comm _ (centerLine N c), signs, ← center_factor hc, Nat.mul_pow R]
  ac_rfl

theorem lifted_moment {c : Int} (hc : c=0 ∨ c=1) (k : Nat) :
    let N := (ordered k c).length
    gridMoment (4*k) (2*N) (lifted k c) =
      (realEnergy k c * slackEnergy k c)^8 * (2^(16*k*N) * (2*N)^((1+c.toNat)*(2*N))) := by
  change gridMoment (4*k) (2*mass k c) (lifted k c) = _
  rw [gridMoment,cell_moment,slackMoment,line_moment hc sum_diagonal,line_moment hc diff_diagonal]
  exact combine k (mass k c) _ _ hc

#print axioms lifted_moment
end QueensGrid
