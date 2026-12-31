module

public import MirrorPeriods.SunsetExtra.Strict
public import MirrorPeriods.SunsetExtra.Fiber

/-!
# Analyticity of the inverse on the disk and across its regular boundary
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

variable {n : ℕ} {y w : ℂ}

/-- The closed disk with its proposed branch point removed. -/
def regularTarget (n : ℕ) := {w : ℂ | ‖w‖ ≤ rho n ∧ w ≠ -(rho n : ℂ)}

/-- The inverse mirror germ, continued over the disk. -/
def mirrorInverse (n : ℕ) := enclosedInverse (mirror n) (shield n)

theorem regular_of_norm (hw : ‖w‖ < rho n) : w ∈ regularTarget n := by
  refine ⟨hw.le,?_⟩
  rintro rfl
  simp [abs_of_pos (rho_pos n)] at hw

theorem regularTarget_connected (n : ℕ) : IsPreconnected (regularTarget n) := by
  apply (convex_ball (0:ℂ) (rho n)).isPreconnected.subset_closure
  · exact fun _ hz => regular_of_norm (by simpa [Metric.mem_ball] using hz)
  rw [closure_ball _ (rho_pos n).ne']
  intro z hz
  simpa [Metric.mem_closedBall] using hz.1

private theorem shield_regular (hn : 4 ≤ n) (hy : y ∈ shield n)
    (hm : mirror n y ∈ regularTarget n) : y ∈ slit n ∧ y ∈ interior (shield n) := by
  have hs : y ∈ slit n := (shield_cases hn hy).resolve_right
    (fun h => hm.2 (h ▸ mirror_threshold hn))
  exact ⟨hs,shield_interior hn hs hm.1⟩

theorem mirror_fiber (hn : 4 ≤ n) (hw : w ∈ regularTarget n) :
    SingleFiber (mirror n) (shield n) w := by
  have h0 : SingleFiber (mirror n) (shield n) 0 := by
    refine ⟨0,⟨?_,mirror_zero n⟩,fun _ hz => mirror_eq_zero.mp hz.2⟩
    norm_num [shield]
  refine h0.propagate (regular_of_norm (by simpa using rho_pos n)) (regularTarget_connected n)
    (shield_compact hn) (mirror_continuousOn hn) ?_ hw
  intro y hy hm
  obtain ⟨hs,hi⟩ := shield_regular hn hy hm
  exact ⟨mirror_analytic hn hs,mirror_deriv_ne hn hs,hi⟩

theorem mirrorInverse_shield (hn : 4 ≤ n) (hw : w ∈ regularTarget n) :
    mirrorInverse n w ∈ shield n := (mirror_fiber hn hw).spec.1

theorem mirror_mirrorInverse (hn : 4 ≤ n) (hw : w ∈ regularTarget n) :
    mirror n (mirrorInverse n w) = w := (mirror_fiber hn hw).spec.2

theorem mirrorInverse_slit (hn : 4 ≤ n) (hw : w ∈ regularTarget n) :
    mirrorInverse n w ∈ slit n := by
  exact (shield_regular hn (mirrorInverse_shield hn hw)
    (by rwa [mirror_mirrorInverse hn hw])).1

theorem mirrorInverse_analytic (hn : 4 ≤ n) (hw : w ∈ regularTarget n) :
    AnalyticAt ℂ (mirrorInverse n) w := by
  have hs := mirrorInverse_slit hn hw
  have hi := shield_interior hn hs (by rw [mirror_mirrorInverse hn hw]; exact hw.1)
  have hm : mirror n (mirrorInverse n w) ∈ regularTarget n := by rwa [mirror_mirrorInverse hn hw]
  rw [← mirror_mirrorInverse hn hw]
  exact (mirror_fiber hn hm).enclosedInverse_analytic (shield_compact hn) (mirror_continuousOn hn)
    (mirror_analytic hn hs) (mirror_deriv_ne hn hs) hi

theorem mirrorInverse_mirror (hn : 4 ≤ n) (hy : y ∈ slit n)
    (hw : mirror n y ∈ regularTarget n) : mirrorInverse n (mirror n y) = y := by
  exact (mirror_fiber hn hw).eval (interior_subset (shield_interior hn hy hw.1)) rfl

theorem mirrorInverse_mirror_of_norm (hn : 4 ≤ n) (hy : ‖y‖ < (mass n)⁻¹) :
    mirrorInverse n (mirror n y) = y :=
  mirrorInverse_mirror hn (slit_of_norm hn hy) (regular_of_norm (mirror_norm_lt hn hy))

theorem mirrorInverse_strictDerivAt_zero (hn : 4 ≤ n) :
    HasStrictDerivAt (mirrorInverse n) 1 0 := by
  have he : ∀ᶠ y in 𝓝 (0:ℂ), mirrorInverse n (mirror n y) = y := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (inv_pos.mpr (mass_pos hn))] with y hy
    exact mirrorInverse_mirror_of_norm hn (by simpa [Metric.mem_ball] using hy)
  simpa using (mirror_strictDeriv_zero hn).to_local_left_inverse one_ne_zero he

theorem mirrorInverse_zero (hn : 4 ≤ n) : mirrorInverse n 0 = 0 := by
  simpa using mirrorInverse_mirror_of_norm hn
    (show ‖(0:ℂ)‖ < (mass n)⁻¹ by simpa using inv_pos.mpr (mass_pos hn))

theorem mirrorInverse_analyticOn (hn : 4 ≤ n) :
    AnalyticOnNhd ℂ (mirrorInverse n) (Metric.ball 0 (rho n)) := by
  exact fun _ hw => mirrorInverse_analytic hn (regular_of_norm (by simpa [Metric.mem_ball] using hw))

end MirrorPeriods.Sunset
