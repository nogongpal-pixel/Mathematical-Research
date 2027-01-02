/-
Model ID: GPT-6 (exact ID unavailable)
Finite calculation for the modified correspondence of Appendix C.
Positions i=0,...,6 refer to X^(6-i) Y^i.  The tame generator acts
with exponents n,11n modulo 120.  After det^(-3) the exponents are
(6+10i-36)n modulo 120.  Frobenius is minus the reversing permutation.
-/
namespace BKN.Inertia

def power (n i : Nat) := ((90 + 10*i)*n) % 120
def powers (n : Nat) :=
  [power n 0, power n 1, power n 2, power n 3, power n 4, power n 5, power n 6]

theorem tame :
    11*11 % 120 = 1 ∧ 12*2 % 120 = 12*52 % 120 ∧
    powers 2 = [60,80,100,0,20,40,60] ∧
    powers 52 = [0,40,80,0,40,80,0] := ⟨rfl,rfl,rfl,rfl⟩

structure Scalars (R : Type) where
  z : R
  add : R → R → R
  sub : R → R → R
  self : ∀ x, sub x x = z

namespace Scalars
variable {R : Type} (s : Scalars R)

/-- Multiply by 1 + X for the fixed middle monomial. -/
def middle (f : Nat → R) : Nat → R
  | 0 => f 0
  | j+1 => s.add (f (j+1)) (f j)

/-- Multiply by 1 - X^2 for a pair interchanged up to a minus sign. -/
def pair (f : Nat → R) : Nat → R
  | 0 => f 0
  | 1 => f 1
  | j+2 => s.sub (f (j+2)) (f j)

/-- Select only the inertia-fixed Frobenius orbits. -/
def onPair (n i : Nat) (f : Nat → R) :=
  match power n i, power n (6-i) with
  | 0, 0 => s.pair f
  | _, _ => f

def clear (n : Nat) (f : Nat → R) :=
  let g := match power n 3 with
    | 0 => s.middle f
    | _ => f
  s.onPair n 0 (s.onPair n 1 (s.onPair n 2 g))

def Ends (f : Nat → R) : Prop := ∃ N, ∀ j, f (j+N) = s.z

/-- For any two constant shell amplitudes the modified factor clears
the first series. The unmodified factor fails to clear the second
whenever its double is nonzero. -/
theorem change (x y : R) (hy : s.add y y ≠ s.z) :
    s.Ends (s.clear 52 (fun _ => x)) ∧ ¬s.Ends (s.clear 2 (fun _ => y)) :=
  ⟨⟨3, fun _ => s.self (s.add x x)⟩,
    fun ⟨N,h⟩ => hy ((congrArg (s.clear 2 (fun _ => y)) (Nat.add_comm N 1)).trans (h 1))⟩

end Scalars
end BKN.Inertia
#print axioms BKN.Inertia.tame
#print axioms BKN.Inertia.Scalars.change
