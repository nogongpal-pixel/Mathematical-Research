module

public import MirrorPeriods.SunsetExtra.RadiusByLimit

/-!
# Reality of the Taylor coefficients
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Metric Finset
open scoped ComplexConjugate

variable {n a j : ℕ} {B : ℕ → ℕ → ℝ} {A : ℕ → ℂ → ℂ} {L : ℕ → ℝ}
  {v z : ℂ} {c : ℝ} {f : ℂ → ℂ}

theorem real_taylor_coeff (hf : AnalyticAt ℂ f 0)
    (he : ∀ᶠ z in 𝓝 (0:ℂ), f (conj z) = conj (f z)) (m : ℕ) :
    (taylorCoeff f m).im = 0 := by
  have ht : HasFPowerSeriesAt f (taylorSeries f) 0 := hf.hasFPowerSeriesAt
  have hc : HasFPowerSeriesAt f
      (FormalMultilinearSeries.ofScalars ℂ fun i => conj (taylorCoeff f i)) 0 := by
    have hl : Tendsto (conj : ℂ → ℂ) (𝓝 0) (𝓝 0) := by simpa using Complex.continuous_conj.tendsto (0:ℂ)
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [hl.eventually (hasFPowerSeriesAt_iff.mp ht),he] with z hz h
    have h₁ := hz.map (conj : ℂ →+* ℂ) Complex.continuous_conj
    simpa only [Function.comp_def,zero_add,h,taylorCoeff,
      FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,map_mul,map_pow,starRingEnd_self_apply] using h₁
  rw [← Complex.conj_eq_iff_im]
  simpa only [FormalMultilinearSeries.coeff_ofScalars,taylorCoeff] using (congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff m)
    (ht.eq_formalMultilinearSeries hc)).symm

theorem sourceLog_one_real (hn : 4 ≤ n) :
    conj (sourceLog n 1) = sourceLog n 1 := by
  simp [sourceLog,logAverage_threshold hn]

theorem sourceLog_conj (hn : 4 ≤ n) (hz : ‖z‖ < 1) :
    sourceLog n (conj z) = conj (sourceLog n z) := by
  have h := torusLog_hasSum (continuous_scaled (n := n)) scaled_nn scaled_le hz
  have h' := torusLog_hasSum (continuous_scaled (n := n)) scaled_nn scaled_le
    (show ‖conj z‖ < 1 by simpa using hz)
  rw [sourceLog_torus hn]
  apply h'.unique
  simpa [Function.comp_def] using h.map (conj : ℂ →+* ℂ) Complex.continuous_conj

theorem AmbientLaw.preLocal_conj (h : AmbientLaw n B A L) (hj : j ≤ n) (hz : ‖z‖ < 1) :
    preLocal A j (conj z) = conj (preLocal A j z) := by
  rcases j with _|j
  · simp [preLocal]
  apply (h.preLocal_series hj (show ‖conj z‖ < 1 by simpa using hz)).unique
  simpa [Function.comp_def] using
    (h.preLocal_series hj hz).map (conj : ℂ →+* ℂ) Complex.continuous_conj

theorem AmbientLaw.localSeries_conj (h : AmbientLaw n B A L) (hn : 4 ≤ n)
    (hj : j ≤ n) (hz : ‖z‖ < 1) : localSeries n A j (conj z) = conj (localSeries n A j z) := by
  rw [localSeries,localSeries,twist,twist,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [eCoeff,sourceLog_conj hn hz,h.preLocal_conj ((Nat.sub_le j i).trans hj) hz]

theorem normal_conj (hn : 4 ≤ n) (hz : ‖z‖ < 1) : normal n (conj z) = conj (normal n z) := by
  rw [normal_formula hn,normal_formula hn,sourceLog_conj hn hz,map_mul,← Complex.exp_conj,
    map_sub,sourceLog_one_real hn]

theorem normalInverse_normal (hn : 4 ≤ n) (hz : ‖z‖ < 1) :
    normalInverse n (normal n z) = z := by
  have h : ‖threshold n * z‖ < (mass n)⁻¹ := by
    rw [norm_mul,threshold_norm hn]
    exact mul_lt_of_lt_one_right (inv_pos.mpr (mass_pos hn)) hz
  rw [normalInverse,normal,mul_div_cancel₀ _ (imageTip_ne n),mirrorInverse_mirror_of_norm hn h,
    mul_div_cancel_left₀ _ (threshold_ne hn)]

theorem normalInverse_at_zero (hn : 4 ≤ n) : normalInverse n 0 = 0 := by
  simp [normalInverse,mirrorInverse_zero hn]

theorem normalInverse_small (hn : 4 ≤ n) :
    ∀ᶠ v in 𝓝 0, ‖normalInverse n v‖ < 1 := by
  obtain ⟨c,hr⟩ := regular_wedge_exists hn
  have ht := (normalInverse_analytic hn hr 0 (zero_wedge hr.pos)).continuousAt.tendsto
  rw [normalInverse_at_zero hn] at ht
  simpa [dist_zero_right] using ht.eventually (ball_mem_nhds _ zero_lt_one)

theorem normalInverse_conj (hn : 4 ≤ n) :
    ∀ᶠ v in 𝓝 0, normalInverse n (conj v) = conj (normalInverse n v) := by
  obtain ⟨c,hr⟩ := regular_wedge_exists hn
  filter_upwards [normalInverse_small hn,(wedge_open c).mem_nhds (zero_wedge hr.pos)] with v hv hw
  have h := normalInverse_normal hn (show ‖conj (normalInverse n v)‖ < 1 by simpa using hv)
  rwa [normal_conj hn hv,normal_normalInverse hn hr hw] at h

theorem AmbientLaw.normalized_real (h : AmbientLaw n B A L)
    (hn : 4 ≤ n) (hj : j ≤ n) (m : ℕ) :
    (taylorCoeff (normalizedLocal n A j) m).im = 0 := by
  obtain ⟨c,hr⟩ := regular_wedge_exists hn
  apply real_taylor_coeff (h.normalized_analytic hn hr hj 0 (zero_wedge hr.pos))
  filter_upwards [normalInverse_small hn,normalInverse_conj hn] with v hv he
  rw [normalizedLocal,normalizedLocal,he,h.localSeries_conj hn hj hv]

theorem AmbientLaw.diagonal_real (h : AmbientLaw n B A L)
    (hn : 4 ≤ n) (ha : a ≤ n-2) (m : ℕ) :
    (taylorCoeff (diagonalDescendant n A a) m).im = 0 := by
  have he := h.diagonal_coeff_relation hn ha m
  apply (mul_eq_zero.mp (show ((-rho n)^m:ℝ)*
    (taylorCoeff (diagonalDescendant n A a) m).im = 0 from ?_)).resolve_left
    (pow_ne_zero _ (neg_ne_zero.mpr (rho_pos n).ne'))
  have him := congrArg Complex.im he
  simpa [imageTip,← Complex.ofReal_neg,← Complex.ofReal_pow,
    h.normalized_real hn (show a+2 ≤ n by omega)] using him

theorem AmbientLaw.descConstant_real (h : AmbientLaw n B A L) (hn : 4 ≤ n)
    (ha : a ≤ n-2) : (descConstant n A L (a+1)).im = 0 := by
  have ht := h.local_coeffLimit hn ha
  unfold CoeffLimit at ht
  have hlim := Complex.continuous_im.continuousAt.tendsto.comp ht
  have he : ((inverseConstant n:ℂ) * descConstant n A L (a+1)).im = 0 := by
    apply tendsto_nhds_unique hlim
    apply tendsto_const_nhds.congr'
    filter_upwards with m
    simp [h.normalized_real hn (show a+2 ≤ n by omega)]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (inverseConstant_pos hn).ne'

end MirrorPeriods.Sunset
