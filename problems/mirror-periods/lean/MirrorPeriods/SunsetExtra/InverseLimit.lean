module

public import MirrorPeriods.SunsetExtra.AffineIdentity

/-!
# The coefficient equivalent of the compositional inverse
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Real

variable {n : ℕ} {c p q : ℝ} {f g P : ℂ → ℂ} {a C : ℂ}

def inverseConstant (n : ℕ) := walkConstant n / (reciprocalMean n)^(alpha n + 1)

theorem taylorCoeff_sub_mul (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (m : ℕ) (a : ℂ) :
    taylorCoeff (fun v => f v - a * g v) m = taylorCoeff f m - a * taylorCoeff g m := by
  have ha : AnalyticAt ℂ (fun v => a * g v) 0 := analyticAt_const.mul hg
  rw [taylorCoeff_formula,taylorCoeff_formula,taylorCoeff_formula,
    iteratedDeriv_fun_sub hf.contDiffAt ha.contDiffAt,iteratedDeriv_const_mul _ hg.contDiffAt]
  ring

theorem taylorCoeff_scale (hf : AnalyticAt ℂ f 0) (a : ℂ) (m : ℕ) :
    taylorCoeff (fun v => f (a*v)) m = a^m * taylorCoeff f m := by
  have h₀ : HasFPowerSeriesAt f (taylorSeries f) 0 := hf.hasFPowerSeriesAt
  have ha : AnalyticAt ℂ (fun v => f (a*v)) 0 := by
    have h : AnalyticAt ℂ f (a*0) := by simpa using hf
    exact h.comp (analyticAt_const.mul analyticAt_id)
  have h₁ : HasFPowerSeriesAt (fun v => f (a*v))
      (FormalMultilinearSeries.ofScalars ℂ fun i => a^i * taylorCoeff f i) 0 := by
    have ht : Tendsto (fun v : ℂ => a*v) (𝓝 0) (𝓝 0) := by simpa using (tendsto_id : Tendsto id (𝓝 (0:ℂ)) (𝓝 0)).const_mul a
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [ht.eventually (hasFPowerSeriesAt_iff.mp h₀)] with v hv
    simpa only [zero_add,FormalMultilinearSeries.coeff_ofScalars,taylorCoeff,
      smul_eq_mul,mul_pow,mul_comm,mul_assoc,mul_left_comm] using hv
  have h₂ : HasFPowerSeriesAt (fun v => f (a*v)) (taylorSeries (fun v => f (a*v))) 0 :=
    ha.hasFPowerSeriesAt
  rw [taylorCoeff,h₂.eq_formalMultilinearSeries h₁,FormalMultilinearSeries.coeff_ofScalars]

/-- Transfer a leading coefficient equivalent from a comparison function, up to
an arbitrary germ analytic at the corner. -/
theorem CoeffLimit.transfer (h : CoeffLimit g (p+1) C) (hc : 0 < c)
    (hc' : c ≤ 1) (hp : 0 ≤ p) (hq : p < q) (hf : AnalyticOnNhd ℂ f (wedge c))
    (hg : AnalyticOnNhd ℂ g (wedge c)) (hP : AnalyticAt ℂ P 1)
    (hd : WedgeOrder c (fun v => f v - a * g v - P v) q) :
    CoeffLimit f (p+1) (a*C) := by
  have ha : AnalyticOnNhd ℂ (fun v => f v - a*g v) (wedge c) :=
    fun z hz => (hf z hz).sub (analyticAt_const.mul (hg z hz))
  have ht := transfer_remainder hc hc' hp ha hP (hd.isLittleO hq)
  unfold CoeffLimit at ht h ⊢
  have hlim := ht.add (h.const_mul a)
  rw [zero_add] at hlim
  apply hlim.congr'
  filter_upwards with m
  rw [taylorCoeff_sub_mul (hf 0 (zero_wedge hc)) (hg 0 (zero_wedge hc))]
  ring

theorem inverseConstant_pos (hn : 4 ≤ n) : 0 < inverseConstant n := by
  exact div_pos (walkConstant_pos hn) (Real.rpow_pos_of_pos (mean_pos hn) _)

theorem normalInverse_coeffLimit (hn : 4 ≤ n) :
    CoeffLimit (normalInverse n) (alpha n + 1) (-(inverseConstant n : ℂ)) := by
  obtain ⟨c,hr⟩ := regular_wedge_exists hn
  have hd : WedgeOrder c (fun v => normalInverse n v - (-(reciprocalMean n:ℂ)⁻¹) * modelLog n v -
      regularInverse hn v) (beta n + 1/4) := by
    simpa only [neg_mul,sub_neg_eq_add] using regularInverse_order hn hr
  have ht := (modelLog_limit hn).transfer hr.pos (by linarith only [hr.small])
    (zero_le_one.trans (alpha_gt hn).le) (beta_transfer n) (normalInverse_analytic hn hr)
    (modelLog_analytic hn hr) (regularInverse_analytic hn) hd
  convert ht using 1
  rw [inverseConstant, Real.rpow_add_one (mean_pos hn).ne']
  push_cast
  ring

theorem inverse_coeff_relation (hn : 4 ≤ n) (m : ℕ) :
    threshold n * taylorCoeff (normalInverse n) m =
      (imageTip n)^m * taylorCoeff (mirrorInverse n) m := by
  obtain ⟨c,hr⟩ := regular_wedge_exists hn
  have hf := normalInverse_analytic hn hr 0 (zero_wedge hr.pos)
  have hg := mirrorInverse_analyticOn hn 0 (Metric.mem_ball_self (rho_pos n))
  have he : (fun v => threshold n * normalInverse n v) =
      (fun v => mirrorInverse n (imageTip n * v)) := funext (threshold_normalInverse hn)
  rw [← taylorCoeff_scale hg,← he,taylorCoeff_formula,taylorCoeff_formula,
    iteratedDeriv_const_mul _ hf.contDiffAt]
  ring

theorem mirrorInverse_coeffLimit (hn : 4 ≤ n) :
    Tendsto (fun m : ℕ => (((m:ℝ)^(alpha n+1):ℝ):ℂ) *
      (-(rho n:ℂ))^m * taylorCoeff (mirrorInverse n) m) atTop
      (𝓝 ((inverseConstant n / mass n:ℝ):ℂ)) := by
  have ht := normalInverse_coeffLimit hn
  unfold CoeffLimit at ht
  have h := ht.const_mul (threshold n)
  rw [show threshold n * -(inverseConstant n:ℂ) = ((inverseConstant n / mass n:ℝ):ℂ) by
    rw [threshold,Complex.ofReal_div]; ring] at h
  apply h.congr'
  filter_upwards with m
  rw [mul_left_comm,inverse_coeff_relation hn,imageTip]
  ring

/-- The coefficient equivalent in the original target and source variables. -/
theorem mirrorInverse_coeff_equivalent (hn : 4 ≤ n) :
    Asymptotics.IsEquivalent atTop
      (fun m : ℕ => (rho n:ℂ)^m * taylorCoeff (mirrorInverse n) m)
      (fun m : ℕ => (-1:ℂ)^m *
        ((inverseConstant n / (mass n * (m:ℝ)^(alpha n+1)) : ℝ) : ℂ)) := by
  have hc := (inverseConstant_pos hn).ne'
  have hm := (mass_pos hn).ne'
  have hp : ((inverseConstant n / mass n:ℝ):ℂ) ≠ 0 := by exact_mod_cast div_ne_zero hc hm
  apply Asymptotics.isEquivalent_iff_exists_eq_mul.mpr
  have ht := (mirrorInverse_coeffLimit hn).div_const ((inverseConstant n / mass n:ℝ):ℂ)
  rw [div_self hp] at ht
  refine ⟨_,ht,?_⟩
  filter_upwards [eventually_gt_atTop 0] with m hm'
  have hq : 0 < (m:ℝ)^(alpha n+1) := by positivity
  simp only [Pi.mul_apply,Complex.ofReal_div,Complex.ofReal_mul,neg_pow (rho n:ℂ)]
  have h₁ : (inverseConstant n:ℂ) ≠ 0 := by exact_mod_cast hc
  have h₂ : (((m:ℝ)^(alpha n+1):ℝ):ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have h₃ := mass_ne hn
  field_simp
  ring_nf
  rw [Nat.mul_comm,pow_mul]
  simp

theorem any_inverse_coeff_equivalent (hn : 4 ≤ n)
    (hf : ∀ᶠ y in 𝓝 (0:ℂ), f (mirror n y) = y) :
    Asymptotics.IsEquivalent atTop
      (fun m : ℕ => (rho n:ℂ)^m * taylorCoeff f m)
      (fun m : ℕ => (-1:ℂ)^m *
        ((inverseConstant n / (mass n * (m:ℝ)^(alpha n+1)) : ℝ) : ℂ)) := by
  simp_rw [taylorCoeff_formula,(inverse_germ_unique hn hf).iteratedDeriv_eq,← taylorCoeff_formula]
  exact mirrorInverse_coeff_equivalent hn

end MirrorPeriods.Sunset
