import A3.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

namespace A3

set_option maxHeartbeats 2000000

theorem act_add (i j : Letter) (x y : Mat) :
    act i j (fun a b => x a b + y a b) = act i j x + act i j y := by
  fin_cases i <;> fin_cases j <;> norm_num [act, br] <;> ring

theorem act_sub (i j : Letter) (x y : Mat) :
    act i j (fun a b => x a b - y a b) = act i j x - act i j y := by
  fin_cases i <;> fin_cases j <;> norm_num [act, br] <;> ring

theorem act_smul (i j : Letter) (c : ℚ) (x : Mat) :
    act i j (fun a b => c * x a b) = c * act i j x := by
  fin_cases i <;> fin_cases j <;> norm_num [act, br] <;> ring

theorem act_zero (i j : Letter) : act i j (fun _ _ => 0) = 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [act, br]

theorem act_congr (i j : Letter) (x y : Mat)
    (h : ∀ a b, a < 4 → b < 4 → x a b = y a b) (hj : j < 4) :
    act i j x = act i j y := by
  fin_cases j <;> fin_cases i <;> norm_num [act, br] at hj ⊢ <;> try (exfalso; exact (by decide : ¬ _) hj)
  all_goals try (congr 1 <;> first | (apply h <;> decide) | (congr 1 <;> apply h <;> decide))

theorem act_congrX (i j : Letter) (x y : Mat)
    (h : ∀ a b, (4 ≤ a ∧ a < 7) → (4 ≤ b ∧ b < 7) → x a b = y a b) (hj : 7 ≤ i ∧ 4 ≤ j ∧ j < 7) :
    act i j x = act i j y := by
  fin_cases j <;> fin_cases i <;> norm_num [act, br] at hj ⊢ <;> try (exfalso; exact (by decide : ¬ _) hj)
  all_goals congr 1 <;> apply h <;> decide
end A3
