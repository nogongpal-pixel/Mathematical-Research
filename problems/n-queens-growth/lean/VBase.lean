import Observable

namespace QueensV
open QueensGeometry QueensGreedy QueensOrient QueensSwitch QueensChain

open QueensGrowth (steps width)

abbrev V := Bool × Int
def verts (c : Int) (e : Cell) : List V :=
  [(false,e.1),(false,e.2),(true,first e),(true,second c e)]
def live (c : Int) (p : List Cell) (v : V) := ∀ x ∈ p, v ∉ verts c x
def hits (c : Int) (S : List Cell) (q : Cell → Nat) (v : V) :=
  total S fun x => if v ∈ verts c x then q x else 0
def clashes (c : Int) (S : List Cell) (q : Cell → Nat) (e : Cell) :=
  total S fun x => if Apart c x e then 0 else q x
def losses (c : Int) (S : List Cell) (q : Cell → Nat) (e : Cell) (v : V) :=
  total S fun x => if v ∈ verts c x then 0 else if Apart c x e then 0 else q x

def Close (a b d : Nat) := a ≤ b+d ∧ b ≤ a+d

variable {k : Nat}
def level (f : Density k) (c : Int) (v : V) := if v.1 then load f c v.2 else f.D
def r (f : Density k) (c : Int) (i : Nat) (v : V) := k*f.D - i*level f c v
def A (f : Density k) (c : Int) (M i : Nat) :=
  k^3*M / ((k-i)^2 * common f c i)
def t (f : Density k) (c : Int) (M i : Nat) (e : Cell) :=
  A f c M i * score f c i e
def X (f : Density k) (c : Int) (M : Nat) (p : List Cell) (v : V) :=
  total (moves k c p) fun e =>
    if v ∈ verts c e then r f c p.length v * t f c M p.length e else 0

structure Clear (f : Density k) (c : Int) (M : Nat) : Prop where
  pos : 0 < M
  div : f.D ∣ M
  exactA : ∀ i ≤ steps k, ((k-i)^2 * common f c i) * A f c M i = k^3*M

def nextX (f : Density k) (c : Int) (M : Nat) (p : List Cell) (v : V) (e : Cell) :=
  if v ∈ verts c e then X f c M p v else X f c M (p ++ [e]) v

def FreeStep (c : Int) : Prop :=
  ∀ {k H M E : Nat} {f : Density k} {p : List Cell} {v : V},
    0 < H → Balanced f c H → Clear f c M → p.length < steps k → 2 ≤ k-p.length →
    live c p v → 8*width k^16*E ≤ M → VertexEstimate f c p M (A f c M p.length*f.D) E →
    (∀ x ∈ moves k c p, ∀ u ∈ verts c x, Close (X f c M p u * f.D) (M*level f c u) (E*f.D)) →
    X f c M p v ≤ 2*M →
    (∀ e ∈ moves k c p, Close (nextX f c M p v e * (k-p.length)^2)
      (X f c M p v * (k-p.length)^2) ((12*fieldSize H*k+28*(k-p.length))*M)) ∧
    Close (total (moves k c p) (fun e => score f c p.length e * nextX f c M p v e) *
      (k-p.length)^2) (Z f c p * X f c M p v * (k-p.length)^2)
      (Z f c p * (24*E*(k-p.length)+452*fieldSize H*M))

end QueensV
