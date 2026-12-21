import PPPfaffFold
import PPBalanceNineDef
import PPLeading

namespace Four.Tower.PrimePower.Balance
open Finset Centre Centered
variable {p : ℕ} [Fact p.Prime]

private theorem nine_fold (pf : PfaffIdentity) (m : ℕ) (v : ℚ) (hv : v≤height m)
    (hn : 0≤v) :
    ∑ s ∈ range (m+1), F9 m s v =
      E (v-5*height m) m*E (-2*height m-v) m/
        (E v m*E (3*height m-v) m) := by
  have hh : 0<height m := by unfold height; positivity
  have hc : rising (1+v) m ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    change 1+v+(i:ℚ) ≠ 0
    positivity
  have eq := pfaff_fold pf m (5*height m) v (by linarith) hc
  simpa only [F9,show 5*height m-2*height m=3*height m by ring] using eq

/-- Evaluate both terminating series in the IX weighted combination. -/
theorem nine_closed_eval (pf : PfaffIdentity) (m : ℕ) :
    let h := height m
    (∑ s ∈ range (m+1), (-F9 m s 0+3*F9 m s h))/2 =
    (3*(E (-(4*h)) m*E (-(3*h)) m/(E h m*E (2*h) m))-
      E (-(5*h)) m*E (-(2*h)) m/E (3*h) m)/2 := by
  let h := height m
  change _=_
  have hh : 0<h := by unfold h height;positivity
  have e0 := nine_fold pf m 0 (by linarith) le_rfl
  have e1 := nine_fold pf m h le_rfl (le_of_lt hh)
  change _ = E (0-5*h) m * E (-2*h-0) m / (E 0 m * E (3*h-0) m) at e0
  simp only [zero_sub,sub_zero,show E 0 m=1 by simp [E],one_mul,neg_mul] at e0
  change _ = E (h-5*h) m * E (-2*h-h) m / (E h m * E (3*h-h) m) at e1
  rw [show h-5*h= -(4*h) by ring,show -2*h-h= -(3*h) by ring,
    show 3*h-h=2*h by ring] at e1
  rw [sum_add_distrib, sum_neg_distrib, ←mul_sum,e0,e1]
  ring

end Four.Tower.PrimePower.Balance
