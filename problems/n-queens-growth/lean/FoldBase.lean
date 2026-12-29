import GridPoints
import GridJensen
import BalancedSum
import StaticEnergy

/-! Restrict a larger even board to the centered orbits of the
requested parity, shifting both doubled coordinates by one on odd boards. -/
namespace QueensFold
open QueensGrid QueensGeometry QueensOrient QueensChain
open QueensGreedy (primaryScore labelScore)
def shift (c : Int) (p : Cell) : Cell := (p.1+(1-c),p.2+(1-c))
def cells (c : Int) (e : Cell) := (positions c e).map (shift c)
def visited (k : Nat) (c : Int) := (edges k).flatMap (cells c)
def W (X : Matrix) (c : Int) (e : Cell) := total (cells c e) (point X)
def S (k : Nat) (X : Matrix) (c : Int) := total (edges k) (W X c)
def use (k : Nat) (X : Matrix) (c d : Int) := labelScore c (edges k) (W X c) d
def diagSum (X : Matrix) (c d : Int) :=
  load X diag (2*d) + load X diag (2*(-d)) +
  (load X plusLine (2*(d+(1-c))) + load X plusLine (2*(-d+(1-c))))
def rawCell (k : Nat) (X : Matrix) (c : Int) :=
  mult (edges k) fun e => W X c e ^ W X c e
def rawSlack (k D : Nat) (X : Matrix) (c : Int) :=
  mult (indices (2*k)) fun d => (4*D-use k X c d)^(4*D-use k X c d)

structure Crop (k N D C : Nat) (X : Matrix) (c : Int) : Prop where
  hc : c=0 ∨ c=1
  size : 4*k+2 ≤ N
  even : N = 2*(N/2)
  ok : Admissible N D X
  full : ∀ p ∈ squareCells N, 0 < point X p ∧ point X p ≤ C

end QueensFold
