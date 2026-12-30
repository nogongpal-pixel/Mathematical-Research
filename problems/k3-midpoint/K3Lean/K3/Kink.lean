import K3.Comparison
import K3.Partial
import K3.ChartSymmetry
import K3.GreenEquation
import Mathlib.Analysis.Calculus.Deriv.Abs

/-! The kink and the forcing in the exact mixed Green equation agree
in the original normalization of the midpoint. -/
open Filter Set
open scoped Topology
noncomputable section
namespace K3.Partial
open Chart
variable {u w : ℝ}

theorem reflected (hw : w ∈ band width) : -w ∈ band width :=
  ⟨neg_le_neg hw.2,by linarith only [hw.1]⟩

theorem S_neg (hu : u ∈ I) (hw : w ∈ band width) : S u (-w) = -S u w := by
  have h := valid hu w
  apply (slopes.inc _ hu).injOn (valid hu _).2 (good_neg h).2
  rw [v_neg_s h,solve hu hw,solve hu (reflected hw)]

theorem normal_neg (hu : u ∈ I) (hw : w ∈ band width) :
    normal u (-w) = normal u w := by
  rw [normal, normal, S_neg hu hw, a_neg (valid hu w)]

theorem W_neg (hu : u ∈ I) (hw : w ∈ band width) : W u (-w) = W u w := by
  rw [W, W, S_neg hu hw, F_neg (valid hu w), neg_mul_neg]

def trace (w : ℝ) := derivWithin (fun t => W t w) (Ici 0) 0

theorem boundary_trace (hw : w ∈ band width) : trace w = |w| :=
  (W_boundary hw).derivWithin (uniqueDiffOn_Ici _ _ self_mem_Ici)

theorem trace_kink : ¬DifferentiableAt ℝ trace 0 := by
  intro h
  apply not_differentiableAt_abs_zero
  apply h.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds (neg_neg_of_pos width_pos) width_pos] with z hz
  exact (boundary_trace hz).symm

theorem green_forcing {h : ℝ} (hh : 0 < h) (hw : w ∈ band width) :
    deriv (deriv (Green.G h 0)) w + 2 * (Green.G h 1 w - Green.G h 0 w)/h^2 =
      2 * trace w / h := by
  rw [boundary_trace hw]
  exact Green.ghost_eq hh w

theorem trial_value {r : ℕ} (t : Trial r) :
    t.v (mid (sample r)) = 2 * (W 0 0 + Green.G (mesh (sample r)) 0 0) := by
  have hp : 0 < mesh (sample r) := inv_pos.mpr (scale_pos _)
  rw [W_origin, t.tip, Anchored.amplitude, Green.G_midpoint hp, Green.value_eq hp]
  ring

end K3.Partial
