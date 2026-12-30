import K3.Extension

/-! Audit of the three evaluations used in the signed contrast. -/
open Posture
namespace K3.Edge

theorem origin_grid (r : ℕ) : Chart.bary 0 0 = coord (mid (sample r)) := by
  rw [Convergence.mid_coord]
  norm_num [Chart.bary,Convergence.midPoint]

theorem end_off_grid (r : ℕ) (a : Point (degree (sample r))) :
    Chart.bary (h r) 0 ≠ coord a := by
  intro he
  let n := sample r
  have e : (1 - (scale n)⁻¹)/2 + 0 = (a 0 : ℝ) / scale n := congrFun he 0
  have hp := scale_pos n
  field_simp at e
  have h' : (scale n) = 2 * (a 0 : ℝ) + 1 := by linarith only [e]
  have h'' : degree n = 2 * a 0 + 1 := by unfold scale at h'; exact_mod_cast h'
  unfold degree at h''
  omega

theorem half_off_grid (r : ℕ) (a : Point (degree (sample r))) :
    Chart.bary (h r / 2) 0 ≠ coord a := by
  intro he
  let n := sample r
  have e : (scale n)⁻¹ / 2 = (a 2 : ℝ) / scale n := congrFun he 2
  have hp := scale_pos n
  field_simp at e
  have h' : (1:ℝ) = 2 * (a 2 : ℝ) := by linarith only [e]
  have h'' : 1 = 2 * a 2 := by exact_mod_cast h'
  omega

end K3.Edge
