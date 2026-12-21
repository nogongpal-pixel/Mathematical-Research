import PPPfaffReduction
import PPSevenAssembly

namespace Four.Tower.PrimePower.Pfaff
open Finset Centered
variable {p : ℕ} [hp : Fact p.Prime]

theorem positive_product_bernoulli_of_reduction (h5 : 5 < p)
    (weighted : Reduced p ((pNum false (Centre.Q p)/pDen false (Centre.Q p)+
      pNum true (Centre.Q p)/pDen true (Centre.Q p))/2)
      ((canonicalRow p .VII).center 1 * ∑ s ∈ range (p/2+1), (canonicalRow p .VII).pos 1 s)) :
    12*(canonicalRow p .VII).center 1*(∑ s ∈ range (p/2+1), (canonicalRow p .VII).pos 1 s) =
      12+7*(p:R p)^3*rationalResidue p (_root_.bernoulli (p-3)) := by
  have halfred := invDen (p:=p) 2 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have meanRed := reduced_mul (Reduced.add hp.out (branch_reduced false h5) (branch_reduced true h5)) halfred
  rw [div_eq_mul_inv] at weighted
  have ew := weighted.unique hp.out meanRed
  rw [mul_assoc,ew]
  have h2 : IsUnit (2:R p) := by simpa using Harmonic.cast_unit hp.out 2 (by omega) (by omega)
  linear_combination mean_bernoulli h5+6*(branch p false+branch p true)*ZMod.mul_inv_of_unit _ h2

end Four.Tower.PrimePower.Pfaff
