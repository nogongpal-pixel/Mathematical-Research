import PPBalanceEight
import PPEightCurveLocal
import PPPfaffEightPositive
import PPSignedBranches

namespace Four.Tower.PrimePower.Balance
open Finset Centre Centered
variable {p : ℕ} [hp : Fact p.Prime]

/-- The upper half with the two numerator factors symmetrized, obtained from
two terminating Pfaff–Saalschütz evaluations. -/
theorem positive8_average (h5 : 5<p) :
    let m := half p 1
    Reduced p ((∑ s ∈ range (p/2+1), (-F8 m s 0 + 3*F8 m s (-height m)))/2)
      (∑ s ∈ range (p/2+1), rationalResidue p (pos8star m s)) :=
  Eight.positive8_average_of_reduced h5 (fun _ hs => star8_residue h5 hs)
    (fun _ hs hpos => star8_dvd h5 hs hpos)

/-- Its full Bernoulli correction, including the factorial center. -/
theorem positive8_star_bernoulli (h5 : 5<p) :
    12*(4*(canonicalRow p .VIII).center 1*
      (∑ s ∈ range (p/2+1), rationalResidue p (pos8star (half p 1) s))) =
      12+91*(p:R p)^3*rationalResidue p (_root_.bernoulli (p-3)) :=
  Pfaff.eight_branch_bernoulli h5 (Pfaff.positive_eight_from_average h5 (positive8_average h5))

end Four.Tower.PrimePower.Balance
