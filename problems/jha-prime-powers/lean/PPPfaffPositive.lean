import PPBalancedEval
import PPPfaffPositiveCore
import PPPfaff
namespace Four.Tower.PrimePower.Pfaff
open Finset Centre Centered
variable {p : ℕ} [Fact p.Prime]

/-- The normalized positive half of the first Jha VII row is the mean of
the two closed Pfaff–Saalschütz product values modulo the fourth power. -/
theorem positive_reduced (h5 : 5<p) :
    Reduced p ((pNum false (Centre.Q p)/pDen false (Centre.Q p) +
        pNum true (Centre.Q p)/pDen true (Centre.Q p))/2)
      ((canonicalRow p .VII).center 1 * ∑ s ∈ range (p/2+1), (canonicalRow p .VII).pos 1 s) :=
  positive_from_evaluated h5 (Balance.positive_closed_of_pfaff Four.PrimePfaff.pfaff h5)

end Four.Tower.PrimePower.Pfaff
