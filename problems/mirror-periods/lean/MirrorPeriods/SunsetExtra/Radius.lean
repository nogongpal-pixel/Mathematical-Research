module

public import MirrorPeriods.SunsetExtra.Singularity

/-!
# Exact Taylor radius of the inverse mirror map
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open scoped NNReal ENNReal

/-- The Taylor series at zero with the usual divided derivatives. -/
def taylorSeries (f : ℂ → ℂ) :=
  FormalMultilinearSeries.ofScalars ℂ fun m => iteratedDeriv m f 0 / (m.factorial : ℂ)

variable {f : ℂ → ℂ} {r : ℝ} {n : ℕ}

theorem taylorSeries_expansion (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (Metric.ball 0 r)) :
    HasFPowerSeriesOnBall f (taylorSeries f) 0 (ENNReal.ofReal r) := by
  have h₀ : HasFPowerSeriesAt f (taylorSeries f) 0 :=
    (hf _ (Metric.mem_ball_self hr)).hasFPowerSeriesAt
  have he : ∀ R : ℝ≥0, 0 < R → (R:ℝ) < r → HasFPowerSeriesOnBall f (taylorSeries f) 0 ↑R := by
    intro R hR hR'
    have hd := (hf.differentiableOn.mono (Metric.closedBall_subset_ball hR')).hasFPowerSeriesOnBall hR
    rwa [h₀.eq_formalMultilinearSeries hd.hasFPowerSeriesAt]
  refine ⟨?_,ENNReal.ofReal_pos.mpr hr,?_⟩
  · apply ENNReal.le_of_forall_nnreal_lt
    intro R hR
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hr] at hR
    rcases eq_or_ne R 0 with rfl|h
    · simp
    exact (he R (pos_of_ne_zero h) hR).r_le
  intro z hz
  rw [Metric.eball_ofReal,Metric.mem_ball] at hz
  obtain ⟨s,hs,hs'⟩ := exists_between hz
  have hs₀ := dist_nonneg.trans_lt hs
  let R : ℝ≥0 := ⟨s,hs₀.le⟩
  apply (he R hs₀ hs').hasSum
  rw [← ENNReal.ofReal_coe_nnreal,Metric.eball_ofReal]
  exact hs

theorem taylorSeries_radius (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (Metric.ball 0 r))
    {w : ℂ} (hw : ‖w‖ = r) (h : ¬ ExtendsAcross f r w) :
    (taylorSeries f).radius = ENNReal.ofReal r := by
  have he := taylorSeries_expansion hr hf
  refine le_antisymm (le_of_not_gt fun hgt => ?_) he.r_le
  have hz : w ∈ Metric.eball 0 (taylorSeries f).radius := by
    rwa [Metric.mem_eball,edist_dist,dist_zero_right,hw]
  apply h
  refine ⟨(taylorSeries f).sum,
    ((taylorSeries f).hasFPowerSeriesOnBall he.radius_pos).analyticAt_of_mem hz,?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [← Metric.eball_ofReal] at hz
  simpa only [zero_add] using (he.sum hz).symm

/-- The genuine divided-derivative Taylor series sums to the inverse throughout
the open disk. -/
theorem mirrorInverse_expansion (hn : 4 ≤ n) :
    HasFPowerSeriesOnBall (mirrorInverse n) (taylorSeries (mirrorInverse n)) 0
      (ENNReal.ofReal (rho n)) :=
  taylorSeries_expansion (rho_pos n) (mirrorInverse_analyticOn hn)

/-- Exact Taylor radius of the compositional inverse in the original variables. -/
theorem mirrorInverse_radius (hn : 4 ≤ n) :
    (taylorSeries (mirrorInverse n)).radius = ENNReal.ofReal (rho n) := by
  refine taylorSeries_radius (rho_pos n) (mirrorInverse_analyticOn hn) ?_
    (mirrorInverse_no_extension hn)
  rw [norm_neg,Complex.norm_of_nonneg (rho_pos n).le]

theorem mirrorInverse_radius_cut (hn : 4 ≤ n) :
    (taylorSeries (mirrorInverse n)).radius = ENNReal.ofReal (cutRadius n) := by
  rw [cutRadius_eq_rho hn,mirrorInverse_radius hn]

theorem inverse_germ_unique (hn : 4 ≤ n) (hf : ∀ᶠ y in 𝓝 (0:ℂ), f (mirror n y) = y) :
    f =ᶠ[𝓝 (0:ℂ)] mirrorInverse n := by
  have hm := (mirror_strictDeriv_zero hn).map_nhds_eq one_ne_zero
  rw [mirror_zero] at hm
  rw [← hm]
  apply eventually_map.mpr
  filter_upwards [hf,Metric.ball_mem_nhds (0:ℂ) (inv_pos.mpr (mass_pos hn))] with y hy hy'
  exact hy.trans (mirrorInverse_mirror_of_norm hn (mem_inner.mp hy')).symm

/-- The radius is independent of the representative of the local inverse. -/
theorem any_inverse_radius (hn : 4 ≤ n) (hf : ∀ᶠ y in 𝓝 (0:ℂ), f (mirror n y) = y) :
    (taylorSeries f).radius = ENNReal.ofReal (rho n) := by
  have he := inverse_germ_unique hn hf
  rw [← mirrorInverse_radius hn]
  simp only [taylorSeries,he.iteratedDeriv_eq]

end MirrorPeriods.Sunset
