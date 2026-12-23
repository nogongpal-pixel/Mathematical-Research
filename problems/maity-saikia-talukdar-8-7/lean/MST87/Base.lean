import MST87.Main
import Mathlib.Tactic.LinearCombination
noncomputable section
namespace MST87
open PowerSeries
open scoped Classical
def phi (d : ℕ) : PS := 1 + 2 * (PowerSeries.mk fun n => if ∃ m : ℕ, n = d * (m+1)^2 then (1 : ℤ) else 0)
def theta (d : ℕ) : PS := 1 + 2 * (PowerSeries.mk fun n => if ∃ m : ℕ, n = d * (m+1)^2 then (-1 : ℤ)^(n/d) else 0)
def psi (d : ℕ) : PS := PowerSeries.mk fun n => if ∃ m : ℕ, n = d * (m*(m+1)/2) then (1 : ℤ) else 0
def F (d : ℕ) : PS := PowerSeries.mk fun n => PowerSeries.coeff n (f n d)
end MST87
