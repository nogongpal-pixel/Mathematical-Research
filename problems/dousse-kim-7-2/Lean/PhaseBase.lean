
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace DK72.Phase
open Finset Real
noncomputable section

def amp (θ : ℝ) (k : ℕ) : ℝ :=
  if θ=0 then ((k:ℝ)+1) else Real.sin (((k:ℝ)+1)*θ/2) / Real.sin (θ/2)

theorem amp_pos {θ : ℝ} {k : ℕ} (ht : 0 ≤ θ) (ha : ((k:ℝ)+1)*θ < 2*π) :
    0 < amp θ k :=
  if h : θ=0 then by simp [amp, h]; positivity
  else
    have hp := lt_of_le_of_ne ht (Ne.symm h)
    have hθ : 0 < sin (θ/2) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by nlinarith [show 0 ≤ (k:ℝ)*θ by positivity])
    have hx : 0 < sin (((k:ℝ)+1)*θ/2) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
    by rw [amp, if_neg h]; exact div_pos hx hθ

def mag (θ : ℝ) (m n : ℕ) : ℝ := ∏ i ∈ range m, amp θ (n+i) / amp θ i

end
end DK72.Phase
