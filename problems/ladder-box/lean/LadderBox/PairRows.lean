import LadderBox.PairMixed
import Mathlib.Tactic.DeriveFintype

/-!
# Per-site classification of the two-gap logarithm

Sites are zero based. The two rows with weight F1 have an extra copy
for tied counts. The F8 terms consist of a mixed site and the right
end of each list. Expanding those multiplicities yields 17 labels.
-/

noncomputable section
namespace LadderBox.OrderedGaps

open Finset

inductive PairRow
  | f1aF | f1aT | f1bF | f1bT | f2 | f3 | f4 | f5 | f6 | f7
  | f8m | f8a | f8b | f9 | f10 | f11 | f12
  deriving DecidableEq, Fintype

variable {n k p : ℕ} {i : Fin n} {a b : Gap n} {r : PairRow}
  {x : ℝ} {t : Option (Fin n) → ℝ}

def rowSite (r : PairRow) (k p : ℕ) (i : Fin n) : Prop :=
  match r with
  | .f1aF => i.val + 2 = k
  | .f1aT => i.val + 2 = k ∧ k = p
  | .f1bF => i.val + 1 = k ∧ 0 < i.val
  | .f1bT => i.val + 1 = k ∧ 0 < i.val ∧ k = p
  | .f2 => i.val + 1 = k ∧ k + 1 = p
  | .f3 => i.val + 1 = k ∧ k = p
  | .f4 => i.val = k ∧ 0 < k ∧ k < p
  | .f5 => i.val = k ∧ k + 1 = p
  | .f6 => i.val = k + 1 ∧ i.val < p
  | .f7 => k + 2 ≤ i.val ∧ i.val < p
  | .f8m => k ≤ i.val ∧ i.val + 2 = p
  | .f8a => i.val = k + 1 ∧ p ≤ i.val
  | .f8b => i.val = p + 1
  | .f9 => k < i.val ∧ i.val + 1 = p
  | .f10 => i.val = k ∧ k = p
  | .f11 => i.val = p ∧ k < p
  | .f12 => p < i.val

instance (r : PairRow) (k p : ℕ) (i : Fin n) : Decidable (rowSite r k p i) := by
  cases r <;> unfold rowSite <;> infer_instance

inductive RowShape
  | forwardF | forwardT | backwardF | backwardT | cross
  deriving DecidableEq

def rowShape (r : PairRow) : RowShape :=
  match r with
  | .f1aF => .forwardF
  | .f1aT | .f2 | .f8m => .forwardT
  | .f1bF | .f4 | .f6 | .f7 | .f8a => .backwardF
  | .f1bT | .f8b => .backwardT
  | .f3 | .f5 | .f9 | .f10 | .f11 | .f12 => .cross

def leftGap (d : RowShape) (i : Fin n) : Gap n :=
  match d with
  | .forwardT | .backwardT => (true,i)
  | _ => (false,i)

def rightGap (d : RowShape) (i : Fin n) : Gap n :=
  match d with
  | .forwardF => (false,followingSite i)
  | .forwardT => (true,followingSite i)
  | .backwardF => (false,previousSite i)
  | .backwardT => (true,previousSite i)
  | .cross => (true,i)

def rowLeft (r : PairRow) (i : Fin n) := leftGap (rowShape r) i
def rowRight (r : PairRow) (i : Fin n) := rightGap (rowShape r) i
def rowLabels (r : PairRow) (i : Fin n) : Finset (Gap n) := {rowLeft r i, rowRight r i}

def rowSource (r : PairRow) (i : Fin n) : Option (Source n) :=
  match r with
  | .f1aF | .f8b => some (.u i)
  | .f1aT | .f2 | .f5 | .f8a => some (.v i)
  | .f1bF | .f4 | .f11 => some (.u (previousSite i))
  | .f1bT => some (.v (previousSite i))
  | .f3 | .f8m => some (.uv i)
  | .f6 | .f10 => some .base
  | .f7 => some (.u (previousSite (previousSite i)))
  | .f9 => none
  | .f12 => some (.uv (previousSite i))

theorem row_distinct (hkp : k ≤ p) (hpn : p ≤ n) (h : rowSite r k p i) :
    rowLeft r i ≠ rowRight r i := by
  cases r <;> simp [rowSite, rowLeft, rowRight, leftGap, rightGap, rowShape,
    previousSite, followingSite, Fin.ext_iff] at h ⊢ <;> omega

end LadderBox.OrderedGaps
end
