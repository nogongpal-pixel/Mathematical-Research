import LadderBox.GapGeometry

/-! # The five possible outcomes of activating a single ladder gap -/

namespace LadderBox.OrderedGaps

inductive SingletonKind where
  | X | Y | Z | W | off
  deriving DecidableEq, Repr

variable {n : ℕ}

/-- The index i is zero based, with false for α and true for β. -/
def singletonKind (k p : ℕ) (a : Gap n) : SingletonKind :=
  let i := a.2.val
  if a.1 then
    if i + 1 = p then (if k = p then .X else .Z)
    else if i = p then .Z else .off
  else
    if i + 1 = k then .X
    else if i = k then (if k = p then .Z else .Y)
    else if k < i ∧ i < p then .W else .off

/-- For W the predecessor is always defined. The other branch is a
total extension at index zero. -/
def previousSite (i : Fin n) : Fin n := ⟨i.val - 1, by omega⟩

noncomputable def singletonCoeff (k p : ℕ) (x : ℝ) (t : Option (Fin n) → ℝ)
    (a : Gap n) : ℝ :=
  match singletonKind k p a with
  | .X => x * t (some a.2) / t none
  | .Y => t none / (x * t (some a.2))
  | .Z => 1
  | .W => t (some (previousSite a.2)) / t (some a.2)
  | .off => 0

end LadderBox.OrderedGaps
