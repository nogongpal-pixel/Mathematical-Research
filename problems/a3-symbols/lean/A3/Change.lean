import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Data.Rat.Defs

/-! Invertible change from the original letter basis to the nine
edge generators b,r,s,e,a,p,q,c,f in this order. -/
namespace A3.Alphabet

def change : Fin 9 → (Fin 9 → ℚ) → ℚ
  | 0, v => v 3
  | 1, v => v 3 + v 6
  | 2, v => -v 0 - v 3 - v 6 - v 8
  | 3, v => v 8
  | 4, v => v 4 + v 5 + v 7 + v 8
  | 5, v => v 2
  | 6, v => -v 1 - v 4 - v 7 - v 8
  | 7, v => v 7
  | 8, v => -v 4 - v 7 - v 8

def invChange : Fin 9 → (Fin 9 → ℚ) → ℚ
  | 0, v => -v 1 - v 2 - v 3
  | 1, v => -v 6 + v 8
  | 2, v => v 5
  | 3, v => v 0
  | 4, v => -v 3 - v 7 - v 8
  | 5, v => v 4 + v 8
  | 6, v => v 1 - v 0
  | 7, v => v 7
  | 8, v => v 3

theorem change_invChange (i : Fin 9) (v : Fin 9 → ℚ) :
    change i (fun j => invChange j v) = v i := by
  fin_cases i <;> simp [change, invChange] <;> ring

theorem invChange_change (i : Fin 9) (v : Fin 9 → ℚ) :
    invChange i (fun j => change j v) = v i := by
  fin_cases i <;> simp [change, invChange] <;> ring

end A3.Alphabet
