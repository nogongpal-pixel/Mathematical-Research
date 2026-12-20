import Mathlib.Algebra.DualNumber
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The rational WZ pair evaluated over the dual numbers of the prime field. -/
namespace Jha.C
noncomputable section
open Finset TrivSqZeroExt

abbrev A (p : ℕ) := DualNumber (ZMod p)
variable {p : ℕ} [Fact p.Prime]
def rise (w : A p) (r : ℕ) : A p := ∏ i ∈ range r, (w + i)
def coeff (p n : ℕ) [Fact p.Prime] : A p :=
  (-1 : A p)^n * (n.factorial : A p)^10 * (((2*n).factorial : A p)^5)⁻¹
def U (n : ℕ) (w : A p) : A p :=
  coeff p n * rise (w-2*(n : A p)) (5*n+1) * (rise w (n+1)^5)⁻¹
def D (p n : ℕ) : A p := (4*(n : A p)+2)^5
def Q (t : A p) := 566*t^2-445*t+89
def P (t z : A p) :=
  (205*t^2-160*t+32)*z^2*(z+4*t)+t^2*(1145*t^2-895*t+179)*z+t^3*Q t
def F (n : ℕ) (w : A p) := (2*w+n)*U n w
def G (n : ℕ) (w : A p) := -(w-2*(n : A p)-1)*P ((n : A p)+1) (w-1) * (D p n)⁻¹ * U n w
def pt (p k : ℕ) : A p := (k : A p) + DualNumber.eps
def f (p n k : ℕ) [Fact p.Prime] : ZMod p := snd (F n (pt p k))
def g (p n k : ℕ) [Fact p.Prime] : ZMod p := snd (G n (pt p k))

end
end Jha.C
