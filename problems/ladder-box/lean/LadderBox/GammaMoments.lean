import LadderBox.Gamma
import LadderBox.GammaDominance
import LadderBox.Ratio
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Centered logarithmic moments of the exponential law

The moment-generating function is exp(γ t) Γ(1+t). Comparing its
convergent expansion with the cubic truncation identifies the moments.
-/

noncomputable section
namespace LadderBox.Ratio
open MeasureTheory Real ProbabilityTheory Asymptotics Filter Topology
open LadderBox.Sector

local notation "γ" => Real.eulerMascheroniConstant

private def law : Measure ℝ := ray.withDensity (fun x => ENNReal.ofReal (exp (-x)))
private def score (x : ℝ) := log x + γ
private def moment (m : ℕ) := ∫ x, score x ^ m ∂law

private theorem law_integral (g : ℝ → ℝ) :
    (∫ x, g x ∂law) = ∫ x, exp (-x) * g x ∂ray := by
  rw [law, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul]

private theorem law_integrable (g : ℝ → ℝ) :
    Integrable g law ↔ Integrable (fun x => exp (-x) * g x) ray := by
  rw [law, integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul]

private theorem score_kernel (t : ℝ) {x : ℝ} (hx : 0 < x) :
    exp (-x) * exp (t * score x) = gammaFactor t x * exp (t * γ) := by
  rw [score, mul_add, exp_add, gammaFactor, rpow_def_of_pos hx, mul_comm t (log x),
    mul_assoc]

private theorem score_mgf {t : ℝ} (ht : -1 < t) :
    mgf score law t = exp (log (Gamma (t+1)) + t*γ) := by
  rw [mgf, law_integral, exp_add, exp_log (Gamma_pos_of_pos (by linarith : 0 < t + 1)),
    ← gammaFactor_integral ht, ← integral_mul_const]
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun _ h => score_kernel t h)

private theorem score_domain : (0 : ℝ) ∈ interior (integrableExpSet score law) := by
  refine mem_interior_iff_mem_nhds.mpr ?_
  filter_upwards [lt_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht
  change Integrable (fun x => exp (t * score x)) law
  rw [law_integrable]
  exact ((gammaFactor_integrable ht).mul_const (exp (t * γ))).congr
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ h => (score_kernel t h).symm)

theorem score_pow_integrable (m : ℕ) :
    Integrable (fun x => exp (-x) * (log x + γ) ^ m) ray :=
  (law_integrable _).mp (integrable_pow_of_mem_interior_integrableExpSet score_domain m)

private theorem moment_zero : moment 0 = 1 := by
  rw [moment, law_integral]
  simpa only [pow_zero, mul_one] using integral_exp_neg_Ioi_zero

private theorem score_mgf_taylor :
    (fun t => mgf score law t -
      (1 + moment 1 * t + moment 2 / 2 * t ^ 2 + moment 3 / 6 * t ^ 3))
      =O[𝓝 (0 : ℝ)] (fun t => t ^ 4) := by
  have hp : HasFPowerSeriesAt (mgf score law)
      (FormalMultilinearSeries.ofScalars ℝ (fun m => moment m / m.factorial)) 0 := by
    simpa only [moment, zero_mul, exp_zero, mul_one] using hasFPowerSeriesAt_mgf score_domain
  have hh := hp.isBigO_sub_partialSum_pow 4
  apply IsBigO.of_norm_right
  refine hh.congr (fun t => ?_) (fun t => (norm_pow t 4).symm)
  norm_num [FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
    FormalMultilinearSeries.ofScalars_apply_eq, Nat.factorial, moment_zero]
  ring

private theorem score_mgf_cubic :
    (fun t => mgf score law t -
      (1 + zetaNat 2 / 2 * t ^ 2 - zetaNat 3 / 3 * t ^ 3))
      =O[𝓝 (0 : ℝ)] (fun t => t ^ 4) := by
  have hh := exp_cubic (a := 0) (b := zetaNat 2 / 2) (c := -(zetaNat 3 / 3))
    (f := fun t => log (Gamma (t + 1)) + t * γ)
    (logGamma_cubic.congr_left fun t => by ring)
  refine hh.congr' ?_ EventuallyEq.rfl
  filter_upwards [lt_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht
  rw [score_mgf ht]
  ring

private theorem extract {p : ℝ → ℝ} {n : ℕ} (hn : n < 4)
    (hc : ContinuousAt p 0) (hh : (fun t => p t * t^n) =O[𝓝 (0 : ℝ)] (fun t => t^4)) :
    p 0 = 0 := by
  obtain ⟨C, hC⟩ := hh.bound
  have ht : Tendsto (fun t : ℝ => C * ‖t‖^(4-n)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [norm_zero, zero_pow (show 4-n ≠ 0 by omega), mul_zero] using
      ((show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).norm.pow (4-n) |>.const_mul C
        |>.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  apply norm_le_zero_iff.mp
  refine le_of_tendsto_of_tendsto (hc.tendsto.norm.mono_left nhdsWithin_le_nhds) ht ?_
  filter_upwards [self_mem_nhdsWithin, hC.filter_mono nhdsWithin_le_nhds] with t ht' h
  have hp : 0 < t := ht'
  simp only [norm_mul, norm_pow] at h
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hp.ne') n)
  rwa [mul_assoc, ← pow_add, Nat.sub_add_cancel hn.le]

private theorem values :
    moment 1 = 0 ∧ moment 2 = zetaNat 2 ∧ moment 3 = -2 * zetaNat 3 := by
  have h := score_mgf_cubic.sub score_mgf_taylor
  have h1 := extract (p := fun t => moment 1 + (moment 2/2-zetaNat 2/2)*t +
      (moment 3/6+zetaNat 3/3)*t^2) (n := 1) (by decide) (by fun_prop)
    (h.congr_left fun t => by ring)
  simp only [mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)] at h1
  have h2 := extract (p := fun t => (moment 2/2-zetaNat 2/2) +
      (moment 3/6+zetaNat 3/3)*t) (n := 2) (by decide) (by fun_prop)
    (h.congr_left fun t => by rw [h1]; ring)
  simp only [mul_zero, add_zero] at h2
  have e2 : moment 2 = zetaNat 2 := by linarith
  have h3 := extract (p := fun _ => moment 3/6+zetaNat 3/3)
    (n := 3) (by decide) continuousAt_const
    (h.congr_left fun t => by rw [h1, e2]; ring)
  exact ⟨h1, e2, by linarith⟩

theorem score_first : (∫ x, exp (-x) * (log x + γ) ∂ray) = 0 := by
  simpa only [moment, law_integral, score, pow_one] using values.1

theorem score_second : (∫ x, exp (-x) * (log x + γ)^2 ∂ray) = zetaNat 2 := by
  simpa only [moment, law_integral, score] using values.2.1

theorem score_third : (∫ x, exp (-x) * (log x + γ)^3 ∂ray) = -2 * zetaNat 3 := by
  simpa only [moment, law_integral, score] using values.2.2

end LadderBox.Ratio
end
