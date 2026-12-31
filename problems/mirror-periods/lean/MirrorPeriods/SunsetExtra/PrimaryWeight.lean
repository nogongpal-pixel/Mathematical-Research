module

public import MirrorPeriods.SunsetExtra.HarmonicDeficit

/-!
# Recovering the first ambient weight from the leading moment
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Metric Finset
variable {n : ℕ} {B : ℕ → ℕ → ℝ} {A : ℕ → ℂ → ℂ} {L : ℕ → ℝ}
  {z : ℂ}

theorem AmbientLaw.ambientRemainder_one (h : AmbientLaw n B A L)
    (hz : z ∈ sourceDomain) :
    ambientRemainder n A L 1 z = A 1 z + Complex.log z * A 0 z - (L 1:ℂ)*A 0 z := by
  simp [ambientRemainder,frobeniusAmbient,twist,sum_range_succ,eCoeff_zero,eCoeff_one,h.primary z hz]

theorem slopeJet_analytic (n : ℕ) (z : ℂ) : AnalyticAt ℂ (slopeJet n) z := by
  have he : deriv (logJet n) = slopeJet n := funext fun u => (logJet_deriv n u).deriv
  rw [← he]; exact (logJet_analytic n z).deriv

theorem tailSlope_order (hn : 4 ≤ n) :
    WedgeOrder (99/100) (tailSlope n) (beta n-1) := by
  refine ⟨_,tailBound_nn n,?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact tailSlope_bound hn (wedge_subset_cap le_rfl hz) (wedge_ne hz)

theorem tailSlope_log_order (hn : 4 ≤ n) :
    WedgeOrder (99/100) (fun z => -(Complex.log z * z) * tailSlope n z) (beta n) := by
  have ha : AnalyticAt ℂ (fun z => Complex.log z * z) 1 :=
    (log_slit_analytic Complex.one_mem_slitPlane).mul analyticAt_id
  have ht := (WedgeOrder.analytic (99/100) ha).neg.mul (tailSlope_order hn)
  simpa only [Complex.log_one,zero_mul,sub_zero,add_sub_cancel] using ht

theorem AmbientLaw.zero_coeffLimit (h : AmbientLaw n B A L) (hn : 4 ≤ n) :
    CoeffLimit (A 0) (alpha n-1+1) (walkConstant n:ℂ) := by
  have ht := moment_powerLimit hn
  unfold PowerLimit at ht
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).congr'
  filter_upwards with m
  simp only [Function.comp_apply,Complex.ofReal_mul,h.taylor (by omega : 0<n),
    h.moment hn,sub_add_cancel]

theorem AmbientLaw.one_coeffLimit (h : AmbientLaw n B A L) (hn : 4 ≤ n) :
    CoeffLimit (A 1) (alpha n) ((L 1:ℂ)*(walkConstant n:ℂ)) := by
  obtain ⟨f,hf,he⟩ := h.regular 1 (by omega)
  let P := fun z => f z - Complex.log z * (1 + z * slopeJet n z)
  have hP : AnalyticAt ℂ P 1 := hf.sub ((log_slit_analytic Complex.one_mem_slitPlane).mul
    (analyticAt_const.add (analyticAt_id.mul (slopeJet_analytic n 1))))
  have hd : WedgeOrder (99/100) (fun z => A 1 z - (L 1:ℂ)*A 0 z - P z) (beta n) := by
    apply (tailSlope_log_order hn).congr
    filter_upwards [self_mem_nhdsWithin,he] with z hz he'
    have hg : f z = ambientRemainder n A L 1 z := he'
    unfold tailSlope P
    rw [hg,h.ambientRemainder_one (wedge_sourceDomain hz),h.primary z (wedge_sourceDomain hz),
      sourceB_relation hn (wedge_subset_cap le_rfl hz) (wedge_ne hz)]
    ring
  have hr : alpha n - 1 < beta n := by unfold beta; linarith
  have ht := (h.zero_coeffLimit hn).transfer (by norm_num : (0:ℝ)<99/100) (by norm_num)
    (sub_nonneg.mpr (alpha_gt hn).le) hr ((h.analytic 1 (by omega)).mono wedge_sourceDomain)
    ((h.analytic 0 (by omega)).mono wedge_sourceDomain) hP hd
  rwa [sub_add_cancel] at ht

theorem AmbientLaw.one_powerLimit (h : AmbientLaw n B A L) (hn : 4 ≤ n) :
    PowerLimit (fun m => B m 1) (alpha n) (L 1 * walkConstant n) := by
  have ht := h.one_coeffLimit hn
  unfold CoeffLimit at ht
  simpa [PowerLimit,Function.comp_def,h.taylor (by omega : 1<n)] using
    Complex.continuous_re.continuousAt.tendsto.comp ht

theorem AmbientLaw.firstWeight_lower (h : AmbientLaw n (ambientCoeff n) A L) (hn : 4 ≤ n) :
    3 * harmonicScale n ≤ L 1 := by
  have ht := moment_powerLimit hn
  unfold PowerLimit at ht
  apply le_of_mul_le_mul_right _ (walkConstant_pos hn)
  apply le_of_tendsto_of_tendsto (ht.const_mul (3 * harmonicScale n)) (h.one_powerLimit hn)
  filter_upwards [eventually_ge_atTop 12] with m hm
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (ambientCoeff_one_lower hn hm) (by positivity)

theorem AmbientLaw.primaryGap_sum (h : AmbientLaw n (ambientCoeff n) A L)
    (hn : 4 ≤ n) {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    HasSum (fun m => primaryGap n L m * x^m) (((L 1:ℂ) * A 0 x - A 1 x).re) := by
  have hz : ‖(x:ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hx]; exact hx'
  have h₀ := (h.series 0 (by omega) _ hz).mul_left (L 1:ℂ)
  have h₁ := h.series 1 (by omega) _ hz
  apply (Complex.hasSum_re (h₀.sub h₁)).congr_fun
  intro m
  simp only [primaryGap,ambientCoeff_zero,← Complex.ofReal_pow,← Complex.ofReal_mul,
    ← Complex.ofReal_sub,Complex.ofReal_re]
  ring

theorem source_real_approach :
    Tendsto (Complex.ofReal : ℝ → ℂ) (𝓝[<] 1) (𝓝[wedge (99/100)] 1) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using Complex.continuous_ofReal.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (1:ℝ)) (s := Set.Iio 1))
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<1)] with x hx
  apply closedExceptOne_subset (by norm_num)
  apply ball_subset_closedExceptOne
  rw [mem_ball,dist_zero_right,Complex.norm_of_nonneg hx.1.le]; exact hx.2

theorem AmbientLaw.primaryGap_limit (h : AmbientLaw n B A L)
    (hn : 4 ≤ n) :
    Tendsto (fun x : ℝ => ((L 1:ℂ)*A 0 x - A 1 x).re)
      (𝓝[<] 1) (𝓝 (descConstant n A L 1).re) := by
  have hg := h.regular_limit (by omega : 1 < n)
  have hl := (log_slit_analytic Complex.one_mem_slitPlane).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := wedge (99/100)))
  have hb := ((sourceB_continuous hn 1 one_cap).mono (wedge_subset_cap le_rfl)).tendsto
  have ht := (hl.mul hb).sub hg
  rw [Complex.log_one,zero_mul,zero_sub,← h.descConstant_one hn] at ht
  apply (Complex.continuous_re.continuousAt.tendsto.comp (ht.comp source_real_approach)).congr'
  filter_upwards [source_real_approach.eventually eventually_mem_nhdsWithin] with x hx
  simp only [Function.comp_apply,h.ambientRemainder_one (wedge_sourceDomain hx),
    h.primary x (wedge_sourceDomain hx)]
  congr 1; ring

theorem AmbientLaw.descConstant_pos (h : AmbientLaw n (ambientCoeff n) A L)
    (hn : 4 ≤ n) :
    0 < (descConstant n A L 1).re := by
  apply lt_of_lt_of_le (show 0 < harmonicScale n / 16 from div_pos (harmonicScale_pos hn) (by norm_num))
  apply ge_of_tendsto (h.primaryGap_limit hn)
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<1)] with x hx
  apply ge_of_tendsto (h.primaryGap_sum hn hx.1.le hx.2).tendsto_sum_nat
  filter_upwards [eventually_ge_atTop 6] with m hm
  exact primaryGap_partial hn (h.firstWeight_lower hn) hm hx.1.le hx.2.le

theorem AmbientLaw.primary_behavior (h : AmbientLaw n (ambientCoeff n) A L)
    (hn : 4 ≤ n) :
    DescendantBehavior n (diagonalDescendant n A 0) := by
  apply h.nonzero_behavior hn (Nat.zero_le _)
  exact fun h₀ => (h.descConstant_pos hn).ne' (congrArg Complex.re h₀)

end MirrorPeriods.Sunset
