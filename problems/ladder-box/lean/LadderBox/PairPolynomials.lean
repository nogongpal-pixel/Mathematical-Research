import LadderBox.PairRows

/-!
# The fourteen two-gap polynomials

Write each polynomial as 1 + a A + b B + ab C. In cross pairs the
alpha gap is always first and the beta gap second, so F11 is written as
1 + b + ab W. The variables a and b have been exchanged in that row.
-/

noncomputable section
namespace LadderBox.OrderedGaps
variable {n : ℕ}

def rowA (r : PairRow) (x : ℝ) (t : Option (Fin n) → ℝ) (i : Fin n) : ℝ :=
  match r with
  | .f1bF | .f1bT | .f3 => x * t (some i) / t none
  | .f4 | .f5 => t none / (x * t (some i))
  | .f6 | .f7 | .f9 => t (some (previousSite i)) / t (some i)
  | .f10 => 1
  | _ => 0

def rowB (r : PairRow) (x : ℝ) (t : Option (Fin n) → ℝ) (i : Fin n) : ℝ :=
  match r with
  | .f3 => x * t (some i) / t none
  | .f5 | .f9 | .f10 | .f11 => 1
  | _ => 0

def rowC (r : PairRow) (x : ℝ) (t : Option (Fin n) → ℝ) (i : Fin n) : ℝ :=
  match r with
  | .f1aF | .f1aT | .f2 | .f3 => x * t (some i) / t none
  | .f1bF | .f1bT => x * t (some (previousSite i)) / t none
  | .f4 | .f11 | .f12 => t (some (previousSite i)) / t (some i)
  | .f6 | .f10 => t none / (x * t (some i))
  | .f7 => t (some (previousSite (previousSite i))) / t (some i)
  | .f9 => 0
  | .f5 | .f8m | .f8a | .f8b => 1

def rowLog (r : PairRow) (x : ℝ) (t : Option (Fin n) → ℝ) (y : Gap n → ℝ) (i : Fin n) : ℝ :=
  let a := y (rowLeft r i)
  let b := y (rowRight r i)
  Real.log (1 + a * rowA r x t i + b * rowB r x t i + rowC r x t i * (a * b)) -
    Real.log (1 + a * rowA r x t i) - Real.log (1 + b * rowB r x t i)

end LadderBox.OrderedGaps
end
