import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Formal series for Dousse and Kim, Conjecture 4.4. -/
noncomputable section
namespace DK
open PowerSeries Finset
abbrev R := PowerSeries ℤ
abbrev q : R := X
def Pos (f : R) : Prop := ∀ d : ℕ, 0 ≤ coeff d f
def geom (j : ℕ) : R := invOfUnit (1 - q ^ j) 1
def recip (a l : ℕ) : R := ∏ i ∈ range l, geom (a+i)
def plus (a l : ℕ) : R := ∏ i ∈ range l, (1 + q ^ (a+i))
def minus (a l : ℕ) : R := ∏ i ∈ range l, (1 - q ^ (a+i))
def target (n : ℕ) : R := (1-q) * plus n n * recip n n + q
def gauss : ℕ → ℕ → R
  | 0, k => if k = 0 then 1 else 0
  | _+1, 0 => 1
  | n+1, k+1 => q^(k+1) * gauss n (k+1) + gauss n k
def B (m r N : ℕ) : R :=
  minus (N+1-r) r * recip 2 (r-1) * recip (m+1) m
def H (n : ℕ) : R := (1-q)*recip n n + q
end DK
