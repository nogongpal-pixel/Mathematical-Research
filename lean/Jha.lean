import Jha.Congruence
import Jha.WZ
import Jha.Combine
import Jha.GTop
import Jha.Sum
import Jha.Term

/-! Equation (9) is indexed by n + 1, so every index is positive. -/
namespace Jha

/-- Jha, equation (9). The conclusion includes convergence of the series. -/
theorem equation_nine :
    HasSum (fun n : ℕ =>
      let t := n+1
      (-1:ℝ)^t * (566*(t:ℝ)^2-445*t+89) * ((3*t).choose t : ℝ) /
        ((t:ℝ)^4 * (2*t-1) * (3*t-1) * ((2*t).choose t : ℝ)^3))
      (-2 * Real.pi^4 / 5) := by
  apply assemble G_one
  simpa only [Nat.cast_zero, zero_add] using
    telescope (fun n k => deriv (F n) ((k:ℂ)+1)) (fun n k => deriv (G n) ((k:ℂ)+1)) _
      (fun n k => by simpa only [Nat.cast_succ] using diff_pair wz n ((k:ℂ)+1) (by simp; positivity))
      G_top first_sum (F_bound U_bound)

end Jha
