module

public import MirrorPeriods.SunsetExtra.Inverse
public import MirrorPeriods.SunsetExtra.PositiveSeries

/-!
# No holomorphic continuation of the Stieltjes transform at threshold
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

variable {n : ℕ} {d : ℝ} {z : ℂ}

/-- A disk about a real interior point, scaled so that 1 corresponds
to the endpoint of the cut. -/
private def chart (n : ℕ) (d : ℝ) (z : ℂ) := threshold n * ((1 - d) + d * z)

private def weight (d : ℝ) (x : Angles n) : ℝ := (1 - (1-d) * scaled x)⁻¹

private def tilt (d : ℝ) (x : Angles n) : ℝ := d * scaled x / (1 - (1-d) * scaled x)

theorem threshold_norm (hn : 4 ≤ n) : ‖threshold n‖ = (mass n)⁻¹ := by
  rw [threshold,norm_neg,norm_inv,Complex.norm_of_nonneg (mass_pos hn).le]

theorem scaled_zero (hn : 4 ≤ n) : scaled (0 : Angles n) = 1 := by
  have h : ((n:ℝ)^2) ≠ 0 := (mass_pos hn).ne'
  simp [scaled,height,walk,Finset.sum_const,norm_step,div_self h]

private theorem denom_pos (hd : 0 < d) (hd' : d < 1) (x : Angles n) :
    0 < 1 - (1-d) * scaled x := by
  exact sub_pos.mpr ((mul_le_of_le_one_right (sub_nonneg.mpr hd'.le) (scaled_le x)).trans_lt
    (sub_lt_self 1 hd))

private theorem weight_ge (hd : 0 < d) (hd' : d < 1) (x : Angles n) :
    1 ≤ weight d x := by
  exact (one_le_inv₀ (denom_pos hd hd' x)).mpr (sub_le_self _
    (mul_nonneg (sub_nonneg.mpr hd'.le) (scaled_nn x)))

private theorem tilt_nn (hd : 0 < d) (hd' : d < 1) (x : Angles n) :
    0 ≤ tilt d x := div_nonneg (mul_nonneg hd.le (scaled_nn x)) (denom_pos hd hd' x).le

private theorem tilt_le (hd : 0 < d) (hd' : d < 1) (x : Angles n) :
    tilt d x ≤ 1 := by
  rw [tilt, div_le_one (denom_pos hd hd' x)]
  linarith [scaled_le x]

private theorem tilt_zero (hn : 4 ≤ n) (hd : 0 < d) : tilt d (0 : Angles n) = 1 := by
  simp [tilt,scaled_zero hn,hd.ne']

private theorem chart_Stieltjes (hn : 4 ≤ n) (hd : 0 < d) (hd' : d < 1) (z : ℂ) :
    Stieltjes n (chart n d z) = geometricAverage (weight d) (tilt d (n := n)) z := by
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h : 1 - (1 - (d:ℂ)) * (scaled x : ℂ) ≠ 0 := by
    exact_mod_cast (denom_pos hd hd' x).ne'
  dsimp only [weight,tilt]
  rw [height_split hn,chart,mul_right_comm (threshold n),threshold_mul hn]
  push_cast
  rw [← mul_inv]
  congr 1
  rw [mul_sub _ 1,mul_one,mul_left_comm _ z,mul_div_cancel₀ _ h]
  ring

private theorem chart_norm (hn : 4 ≤ n) (hd : 0 < d) (hd' : d < 1)
    (hz : ‖z‖ < 1) : ‖chart n d z‖ < (mass n)⁻¹ := by
  rw [chart,norm_mul,threshold_norm hn]
  apply mul_lt_of_lt_one_right (inv_pos.mpr (mass_pos hn))
  apply lt_of_le_of_lt (norm_add_le _ _)
  rw [norm_mul,Complex.norm_of_nonneg hd.le,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_of_nonneg (sub_nonneg.mpr hd'.le)]
  linarith only [mul_lt_of_lt_one_right hd hz]

private theorem chart_dist (hn : 4 ≤ n) (hd : 0 < d) (hz : ‖z‖ ≤ 3) :
    dist (chart n d z) (threshold n) ≤ d * (4 / mass n) := by
  rw [dist_eq_norm,chart,show threshold n * ((1 - d) + d * z) - threshold n =
    threshold n * d * (z-1) by ring,norm_mul,norm_mul,threshold_norm hn,Complex.norm_of_nonneg hd.le]
  have hp := mass_pos hn
  have h : ‖z - 1‖ ≤ 4 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one]
    linarith
  refine (mul_le_mul_of_nonneg_left h (show 0 ≤ (mass n)⁻¹ * d by positivity)).trans ?_
  exact le_of_eq (by ring)

/-- The Stieltjes transform admits no holomorphic continuation through the real
edge, even if agreement is only imposed on the smaller input disk. -/
theorem Stieltjes_no_extension (hn : 4 ≤ n) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g (threshold n))
    (he : ∀ᶠ y in 𝓝 (threshold n), ‖y‖ < (mass n)⁻¹ → g y = Stieltjes n y) : False := by
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff.mp (hg.eventually_analyticAt.and he)
  have hp : 0 < 4 / mass n := div_pos (by norm_num) (mass_pos hn)
  obtain ⟨d,hd,hdr⟩ := exists_between (lt_min zero_lt_one (div_pos hr hp))
  obtain ⟨hd',hdr'⟩ := lt_min_iff.mp hdr
  have hdist : ∀ z : ℂ, ‖z‖ ≤ 3 → dist (chart n d z) (threshold n) < r :=
    fun z hz => (chart_dist hn hd hz).trans_lt ((lt_div_iff₀ hp).mp hdr')
  have hweight : Continuous (weight d (n := n)) :=
    Continuous.inv₀ (by fun_prop) (fun x => (denom_pos hd hd' x).ne')
  have htilt : Continuous (tilt d (n := n)) :=
    Continuous.div (by fun_prop) (by fun_prop) (fun x => (denom_pos hd hd' x).ne')
  refine geometricMean_obstruction hweight htilt (weight_ge hd hd') (tilt_nn hd hd')
    (tilt_le hd hd') (tilt_zero hn hd) (f := g ∘ chart n d) ?_ ?_
  · intro z hz
    have h := (hs (hdist z (by simpa [Metric.mem_closedBall] using hz))).1
    exact (h.differentiableAt.comp z (by unfold chart; fun_prop)).differentiableWithinAt
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
  have h : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
  exact ((hs (hdist z (h.le.trans (by norm_num)))).2
    (chart_norm hn hd hd' h)).trans (chart_Stieltjes hn hd hd' z)

end MirrorPeriods.Sunset
