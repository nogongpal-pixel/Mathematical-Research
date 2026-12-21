import PPBalanceNine
import PPBalanceNineEval
import PPPfaffNinePositiveCore
import PPPfaff
namespace Four.Tower.PrimePower.Pfaff
open Finset Centre Centered
variable {p : ℕ} [Fact p.Prime]

theorem positive_nine_reduced (h5 : 5<p) :
    Reduced p (3*((3*(q9Num true (Centre.Q p)/q9Den true (Centre.Q p)) -
        q9Num false (Centre.Q p)/q9Den false (Centre.Q p))/2))
      ((canonicalRow p .IX).center 1 * ∑ s ∈ range (p/2+1), (canonicalRow p .IX).pos 1 s) := by
  apply positive_nine_from_evaluated h5
  have u := Balance.Nine.positive_average (p:=p) h5
  have v := Balance.nine_closed_eval Four.PrimePfaff.pfaff (half p 1)
  dsimp only at u v ⊢
  have hm : p/2=half p 1 := by simp [half]
  rw [hm,v] at u
  simpa only [hm] using u

end Four.Tower.PrimePower.Pfaff
