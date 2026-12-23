import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace KS
noncomputable section
open Finset
abbrev Series := PowerSeries ℤ
def tau (m : ℕ) : ℤ := (Nat.divisors m).card
def sigma (m : ℕ) : ℤ := ∑ d ∈ Nat.divisors m, (d : ℤ)
def R (h m : ℕ) : ℤ := ∑ i ∈ range (m+1), ∑ j ∈ range (m+1),
  if 0<i ∧ 0<j ∧ i^2+h*j^2=m then (1:ℤ) else 0
def sq (n : ℕ) : ℤ := if 0<n ∧ (Nat.sqrt n)^2=n then 1 else 0
def a (n : ℕ) : ℤ := (-1)^n * sq n
def c (n : ℕ) : ℤ := (a n + tau n) / 2
def D : Series := PowerSeries.mk tau
def L : Series := PowerSeries.mk sigma
def A : Series := PowerSeries.mk a
def S : Series := PowerSeries.mk sq
def C : Series := PowerSeries.mk c
abbrev cf (n : ℕ) (f : Series) : ℤ := PowerSeries.coeff n f
def diff (N : ℕ) (f : Series) : ℤ := cf (4*N) f - cf N f
def Good (N : ℕ) : Prop := N%8 = 3 ∨ N%8 = 5
end
end KS
