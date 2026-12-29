import RealProfile
import Residues

/-!
# Ordinary fractional queens boards

A sparse n × n matrix is a list of cells in doubled centered coordinates
with natural weights. Unlisted cells have zero weight. Unique positions
mean zero padding leaves the entropy moment unchanged, since 0^0 = 1.
Weights are numerators with common denominator D. The two diagonal
families use signed labels (x ± y)/2. A cutoff t ≥ n−1 includes all
diagonals. Additional labels represent empty lines of slack D.
-/

namespace QueensGrid
open QueensGeometry QueensChain
abbrev Matrix := List (Cell × Nat)

def load (X : Matrix) (f : Cell → Int) (i : Int) : Nat :=
  total X (fun p => if f p.1 = i then p.2 else 0)

def plusLine (p : Cell) := p.1 + p.2

structure Admissible (n D : Nat) (X : Matrix) : Prop where
  nodup : (X.map Prod.fst).Nodup
  inside : ∀ p ∈ X, AxisN n p.1.1 ∧ AxisN n p.1.2
  rows : ∀ i, AxisN n i → load X Prod.fst i = D
  columns : ∀ j, AxisN n j → load X Prod.snd j = D
  sum : ∀ d, load X plusLine (2*d) ≤ D
  diff : ∀ d, load X diag (2*d) ≤ D

def positiveLabels (t : Nat) : List Int := (List.range t).map (fun i : Nat => (i : Int)+1)
def signedLabels (t : Nat) : List Int :=
  positiveLabels t ++ (positiveLabels t).map Int.neg ++ [0]

def cellMoment (X : Matrix) := QueensGrowth.moment (X.map Prod.snd)

def lineMoment (t D : Nat) (X : Matrix) (f : Cell → Int) :=
  QueensGrowth.moment ((signedLabels t).map (fun d => D - load X f (2*d)))

def slackMoment (t D : Nat) (X : Matrix) :=
  lineMoment t D X plusLine * lineMoment t D X diag

def gridMoment (t D : Nat) (X : Matrix) := cellMoment X * slackMoment t D X

end QueensGrid
