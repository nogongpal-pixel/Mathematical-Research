module

public import MirrorPeriods.SunsetExtra.Geometry

/-!
# A positive-coefficient obstruction for averaged geometric series
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open scoped NNReal ENNReal

variable {n : ℕ} {A Z : Angles n → ℝ} {z : ℂ}

def geometricAverage (A Z : Angles n → ℝ) (z : ℂ) :=
  ∫ x, (A x : ℂ) * (1 - z * (Z x : ℂ))⁻¹ ∂torus n

def geometricMeanSeries (A Z : Angles n → ℝ) :=
  FormalMultilinearSeries.ofScalars ℂ fun m =>
    ((∫ x, A x * Z x ^ m ∂torus n : ℝ) : ℂ)

theorem geometricMean_hasSum (hA : Continuous A) (hZ : Continuous Z)
    (hZ₀ : ∀ x, 0 ≤ Z x) (hZ₁ : ∀ x, Z x ≤ 1) (hz : ‖z‖ < 1) :
    HasSum (fun m : ℕ => z^m * ((∫ x, A x * Z x ^ m ∂torus n : ℝ) : ℂ))
      (geometricAverage A Z z) := by
  let F : ℕ → Angles n → ℂ := fun m x => (A x : ℂ) * (z * (Z x : ℂ))^m
  have hu : ∀ x, ‖z * (Z x : ℂ)‖ ≤ ‖z‖ := by
    intro x
    rw [norm_mul,Complex.norm_of_nonneg (hZ₀ x)]
    exact mul_le_of_le_one_right (norm_nonneg _) (hZ₁ x)
  have h : HasSum (fun m => ∫ x, F m x ∂torus n) (geometricAverage A Z z) := by
    refine hasSum_integral_of_dominated_convergence (F := F)
      (fun m x => ‖A x‖ * ‖z‖^m) ?_ ?_ ?_ ?_ ?_
    · intro m
      exact (int_torus (by unfold F; fun_prop)).aestronglyMeasurable
    · intro m
      refine Eventually.of_forall fun x => ?_
      simp only [F,norm_mul,norm_pow,Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (norm_nonneg z)
        (norm_nonneg _)) (by simpa only [norm_mul,Complex.norm_real] using hu x) m) (norm_nonneg _)
    · exact Eventually.of_forall fun x =>
        (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left _
    · simp_rw [tsum_mul_left]
      exact (int_torus hA.norm).mul_const _
    exact Eventually.of_forall fun x => (hasSum_geometric_of_norm_lt_one
      ((hu x).trans_lt hz)).mul_left _
  refine h.congr_fun fun m => ?_
  rw [← integral_complex_ofReal,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [F,Complex.ofReal_mul,Complex.ofReal_pow,mul_pow]
  ring

theorem geometricMean_expansion (hA : Continuous A) (hZ : Continuous Z)
    (hZ₀ : ∀ x, 0 ≤ Z x) (hZ₁ : ∀ x, Z x ≤ 1) :
    HasFPowerSeriesAt (geometricAverage A Z) (geometricMeanSeries A Z) 0 := by
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
  simp only [geometricMeanSeries,FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,zero_add]
  exact geometricMean_hasSum hA hZ hZ₀ hZ₁ (by simpa [Metric.mem_ball] using hz)

private theorem bump_le {a t : ℝ} (ha : 1 ≤ a) (ht : 0 ≤ t)
    (ht' : t ≤ 1) (m : ℕ) : max 0 (2*t-1) ≤ a * (2*t)^m := by
  have h := zero_le_one.trans ha
  have hp : 0 ≤ a * (2*t)^m := by positivity
  apply max_le hp
  by_cases ht₀ : 2*t < 1
  · exact (sub_nonpos.mpr ht₀.le).trans hp
  exact (show 2*t - 1 ≤ 1 by linarith).trans (one_le_mul_of_one_le_of_one_le ha
    (one_le_pow₀ (not_lt.mp ht₀)))

private theorem geometricMean_growth (hA : Continuous A) (hZ : Continuous Z)
    (hA₁ : ∀ x, 1 ≤ A x) (hZ₀ : ∀ x, 0 ≤ Z x) (hZ₁ : ∀ x, Z x ≤ 1) (h0 : Z 0 = 1) :
    ¬ Tendsto (fun m : ℕ => (2:ℝ)^m * ∫ x, A x * Z x ^ m ∂torus n) atTop (𝓝 0) := by
  let g : Angles n → ℝ := fun x => max 0 (2*Z x-1)
  have hc : Continuous g := by unfold g; fun_prop
  have hg : 0 < ∫ x, g x ∂torus n :=
    integral_pos_of_integrable_nonneg_nonzero (x := 0) hc (int_torus hc)
      (fun _ => le_max_left _ _) (by norm_num [g,h0])
  intro he
  refine hg.not_ge (ge_of_tendsto he (Eventually.of_forall fun m => ?_))
  rw [← integral_const_mul]
  apply integral_mono (int_torus hc) (int_torus (by fun_prop))
  intro x
  convert bump_le (hA₁ x) (hZ₀ x) (hZ₁ x) m using 1
  ring

/-- A holomorphic representative of this germ cannot reach a closed ball of
radius three. The test term at two has uniformly positive real part. -/
theorem geometricMean_obstruction (hA : Continuous A) (hZ : Continuous Z)
    (hA₁ : ∀ x, 1 ≤ A x) (hZ₀ : ∀ x, 0 ≤ Z x) (hZ₁ : ∀ x, Z x ≤ 1) (h0 : Z 0 = 1)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.closedBall 0 3))
    (he : f =ᶠ[𝓝 0] geometricAverage A Z) : False := by
  have hd : DifferentiableOn ℂ f (Metric.closedBall 0 ((3 : ℝ≥0) : ℝ)) := by simpa using hf
  have hp := hd.hasFPowerSeriesOnBall (by norm_num)
  have heq := hp.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
    (geometricMean_expansion hA hZ hZ₀ hZ₁) he
  rw [heq] at hp
  have hz : (2:ℂ) ∈ Metric.eball 0 ((3 : ℝ≥0) : ℝ≥0∞) := by
    rw [Metric.mem_eball,edist_lt_coe,← NNReal.coe_lt_coe,coe_nndist,dist_zero_right]
    norm_num
  have ht := (hp.hasSum hz).summable.tendsto_atTop_zero
  have hr := Complex.continuous_re.continuousAt.tendsto.comp ht
  apply geometricMean_growth hA hZ hA₁ hZ₀ hZ₁ h0
  simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff,geometricMeanSeries,
    FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,Function.comp_def,← Complex.ofReal_ofNat,
    ← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re,Complex.zero_re] using hr

end MirrorPeriods.Sunset
