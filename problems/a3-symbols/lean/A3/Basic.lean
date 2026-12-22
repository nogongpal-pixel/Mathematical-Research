import Mathlib.Data.Rat.Defs
namespace A3

abbrev Letter := Fin 9
abbrev Mat := Letter → Letter → ℚ

def cross (i j : Letter) : Prop :=
  (4 ≤ i ∧ j < 4) ∨ (7 ≤ i ∧ 4 ≤ j ∧ j < 7)

def br (x : Mat) (i j : Letter) : ℚ := x i j - x j i

/-- Dual alphabet b,r,s,e,a,p,q,c,f numbered from zero. -/
def act (i j : Letter) (x : Mat) : ℚ :=
  match i.val, j.val with
  | 4, 0 => br x 0 1
  | 5, 1 => br x 1 2 - br x 0 2
  | 5, 2 => br x 2 1 - br x 2 0
  | 6, 1 => br x 1 3 - br x 0 3
  | 6, 3 => br x 3 1 - br x 3 0
  | 7, 2 => br x 2 3
  | 7, 3 => br x 3 2
  | 8, 0 => br x 0 3
  | 8, 1 => br x 1 3
  | 8, 3 => br x 3 1
  | 7, 5 => br x 5 6
  | 7, 6 => br x 6 5
  | 8, 5 => br x 6 5
  | 8, 6 => br x 6 4
  | _, _ => 0

def Pairs (x : Mat) : Prop :=
  ∀ i j, cross i j → x i j - x j i = act i j x

end A3
