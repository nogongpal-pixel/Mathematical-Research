import PPPositiveBern
import PPPfaffPositive

namespace Four.Tower.PrimePower.Pfaff
open Finset Centered
variable {p : ℕ} [Fact p.Prime]

/-- The complete positive half, including the central term, with its
Bernoulli correction for every prime p>5. -/
theorem positive_product_bernoulli (h5 : 5 < p) :
    12*(canonicalRow p .VII).center 1*(∑ s ∈ range (p/2+1), (canonicalRow p .VII).pos 1 s) =
      12+7*(p:R p)^3*rationalResidue p (_root_.bernoulli (p-3)) :=
  positive_product_bernoulli_of_reduction h5 (positive_reduced h5)

theorem seven_of_negative (h5 : 5 < p) {r : ℕ} (hr : 1 ≤ r)
    (neg : 4*(∑ s ∈ range (p/2+1), (canonicalRow p .VII).neg 1 s) =
      -7*(p:R p)^3*rationalResidue p (_root_.bernoulli (p-3))) :
    Congruent p (2*r+4) (total t7 (p^r)) ((p:ℚ)^(2*r)*(1-bernoulliTerm p)) := by
  apply seven_from_residue h5 hr
  apply seven_of_blocks h5 (positive_product_bernoulli h5)
  rw [mul_assoc,center_neg_first h5]
  exact neg

end Four.Tower.PrimePower.Pfaff
