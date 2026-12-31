module

public import MirrorPeriods.SunsetExtra.AmbientSeries
public import MirrorPeriods.SunsetExtra.DescendantData

/-!
# The primary period and the analytic torus average
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open Finset MeasureTheory Filter
open scoped Topology



variable {n : ℕ} {z : ℂ}

theorem ambient_sourceB_analytic (hn : 4 ≤ n) :
    AnalyticOnNhd ℂ (sourceB n) sourceDomain := by
  intro z hz
  have h₁ := (mirror_analytic hn ((sourceDomain_iff hn).mp hz)).deriv
  have h₂ := (h₁.comp (analyticAt_const.mul analyticAt_id)).div
    (log_analytic_domain hn z hz).cexp (Complex.exp_ne_zero _)
  refine h₂.congr ?_
  filter_upwards [sourceDomain_open.mem_nhds hz] with w hw
  change deriv (mirror n) (threshold n * w) / Complex.exp (sourceLog n w) = _
  rw [(mirror_deriv hn ((sourceDomain_iff hn).mp hw)).deriv, sourceLog, sourceB]
  exact mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)

theorem ambient_primary_germ (hn : 4 ≤ n) :
    ambientExt n 0 =ᶠ[𝓝 0] sourceB n := by
  have he : sourceB n = geometricAverage (fun _ : Angles n => 1) scaled := by
    funext w
    simp [sourceB, geometricAverage, Stieltjes, normalized_height hn]
  have hp := geometricMean_expansion (continuous_const (y := (1:ℝ)))
    (continuous_scaled (n := n)) scaled_nn scaled_le
  rw [← he] at hp
  filter_upwards [hp.eventually_hasSum_sub, Metric.ball_mem_nhds (0:ℂ) zero_lt_one] with w hw hw'
  rw [Metric.mem_ball, dist_zero_right] at hw'
  refine (ambientExt_hasSum hn (by omega : 0 < n) hw').unique (hw.congr_fun fun k => ?_)
  simp [geometricMeanSeries, moment, mul_comm]

theorem ambientExt_zero (hn : 4 ≤ n) (hz : 1-z ∈ Complex.slitPlane) :
    ambientExt n 0 z = sourceB n z := by
  obtain ⟨a,ha,hz'⟩ := damping_exists hz
  have hi : ambientDomain a ⊆ sourceDomain :=
    fun _ hw => ambientDomain_slit ha hw
  exact ((ambientExt_analytic hn (by omega : 0 < n)).mono hi).eqOn_of_preconnected_of_eventuallyEq
    ((ambient_sourceB_analytic hn).mono hi) (ambientDomain_convex a).isPreconnected
    (ambientChart_zero a) (ambient_primary_germ hn) hz'

end MirrorPeriods.Sunset