import LadderBox.SingletonKind

/-! # Values and total contribution of the single gaps -/

namespace LadderBox.OrderedGaps

/-- Each active gap selects one value, and inactive gaps contribute zero. -/
def kindValue {α : Type*} [Zero α] (s : SingletonKind) (X Y Z W : α) : α :=
  match s with
  | .X => X
  | .Y => Y
  | .Z => Z
  | .W => W
  | .off => 0

/-- Total signed-gap contribution in the ordered sector `k ≤ p ≤ n`.
The last correction makes the W coefficient zero in tied sectors. -/
noncomputable def singletonTotal (n k p : ℕ) (X Y Z W : ℝ) : ℝ :=
  let d : ℝ := if k = p then 1 else 0
  let l := (n : ℝ) - k
  let r := (n : ℝ) - p
  (k : ℝ) * (1 + d) * X + l * (1 - d) * Y +
    ((p : ℝ) * (1 - d) + r * (1 + d)) * Z +
    ((l * (l - 1) - r * (r + 1)) / 2 + r * d) * W

end LadderBox.OrderedGaps
