import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

noncomputable section
open Finset
namespace Hook

def offsets (M : ℕ) (S : Finset ℕ) (s a : ℕ) : List ℕ :=
  (List.range a).filter fun j => decide ((s + (M-1)*(j+1)) % M ∈ S)

def coeff (M : ℕ) (S : Finset ℕ) (t : ℕ) : ℝ :=
  ∑ a ∈ range t, ∑ s ∈ S, 1 / ((M:ℝ) * ((t-a:ℕ) + ((offsets M S s a).length : ℝ)))

def valid (p : ℤ → ℝ) : Prop :=
  Monotone p ∧ (∀ z, z < 0 → p z = 0) ∧ (∀ z, 0 ≤ p z)

def partSum (p : ℤ → ℝ) (n : ℕ) := ∑ j ∈ range (n+1), p j

def Mean (p : ℤ → ℝ) (f : ℕ → ℝ) (c : ℝ) : Prop :=
  ∃ K : ℝ, ∀ n : ℕ, |f n - c * partSum p n| ≤ K * p n

def start (M s a : ℕ) := a + 1 + (s + (M-1)*(a+1)) % M

end Hook
