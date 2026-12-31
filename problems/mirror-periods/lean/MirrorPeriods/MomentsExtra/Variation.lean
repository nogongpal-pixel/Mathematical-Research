module

public import MirrorPeriods.MomentsExtra.Sector

/-!
# Lipschitz perturbations of the logarithmic observable
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Moments

open Finset PowerSeries Filter
open scoped Topology
open MeasureTheory PowerSeries.WithPiTopology


def varied (σ x : ℝ) := softplus x + σ * logistic x

def variedSlope (σ x : ℝ) := (1 - logistic x) * (1 - σ * logistic x)

variable {σ τ a b d : ℝ}

theorem varied_deriv (σ x : ℝ) : HasDerivAt (varied σ) (variedSlope σ x) x := by
  have h := (softplus_deriv x).fun_add ((logistic_deriv x).const_mul σ)
  convert! h using 1
  unfold variedSlope
  ring

theorem varied_bound (hσ : σ ∈ Set.Icc (-1:ℝ) 1) (x : ℝ) :
    0 ≤ variedSlope σ x ∧ variedSlope σ x ≤ 1 := by
  have h := logistic_inside x
  have hm := mul_le_mul_of_nonneg_right hσ.1 h.pos.le
  refine ⟨mul_nonneg h.sub.le (sub_nonneg.mpr
    ((mul_le_of_le_one_left h.pos.le hσ.2).trans h.lt.le)), ?_⟩
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_left hm 1) h.sub.le).trans ?_
  nlinarith only [sq_nonneg (logistic x)]

theorem varied_step (hσ : σ ∈ Set.Icc (-1:ℝ) 1) (x : ℝ) (hd : 0 < d) :
    varied σ x ≤ varied σ (x+d) ∧ varied σ (x+d) - varied σ x ≤ d := by
  have hv : Monotone (varied σ) :=
    monotone_of_deriv_nonneg (fun t => (varied_deriv σ t).differentiableAt)
      fun t => (varied_bound hσ t).1.trans_eq (varied_deriv σ t).deriv.symm
  have hu : Monotone (fun t => t - varied σ t) := by
    have hu (t : ℝ) := (hasDerivAt_id' t).fun_sub (varied_deriv σ t)
    exact monotone_of_deriv_nonneg (fun t => (hu t).differentiableAt) fun t =>
      (sub_nonneg.mpr (varied_bound hσ t).2).trans_eq (hu t).deriv.symm
  have hx := le_add_of_nonneg_right (a := x) hd.le
  exact ⟨hv hx, by linarith only [hu hx]⟩

theorem grid_variation (hσ : σ ∈ Set.Icc (-1:ℝ) 1) (hτ : τ ∈ Set.Icc (0:ℝ) 1)
    (a : ℝ) (hd : 0 < d) (i : ℕ) :
    let f := fun j => τ * Real.exp (-d) * varied σ (walk a d j)
    f i ≤ f (i+1) ∧ f (i+1) - f i ≤ 1 - Real.exp (-d) := by
  have h := varied_step hσ (walk a d i) hd
  have hp := mul_nonneg hτ.1 (Real.exp_pos (-d)).le
  dsimp only
  rw [walk_step, ← mul_sub]
  refine ⟨mul_le_mul_of_nonneg_left h.1 hp, (mul_le_mul_of_nonneg_left h.2 hp).trans ?_⟩
  refine (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (Real.exp_pos (-d)).le hτ.2) hd.le).trans ?_
  rw [Real.exp_neg, inv_mul_eq_div, le_sub_iff_add_le, ← one_div (Real.exp d),
    ← add_div, div_le_iff₀ (Real.exp_pos d), one_mul]
  exact Real.add_one_le_exp d

variable {g : ℝ → ℝ} {s : List ℝ}

theorem Profile.varied_window (hg : Profile g) (hab : a < b)
    (hσ : σ ∈ Set.Icc (-1:ℝ) 1) (hτ : τ ∈ Set.Icc (0:ℝ) 1) :
    Hausdorff (exponential (centerQuot (windowSeries g 1 a b)
      (windowSeries g (fun x => τ * varied σ x) a b))) := by
  have hr : Tendsto (fun n => Real.exp (-width a b n)) atTop (𝓝 1) := by
    simpa using (width_lim a b).neg.rexp
  have hf := hg.lim_window hab (f := fun _ => (1:ℝ)) continuous_const
    (tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ)))
  simp only [one_mul] at hf
  have hc : Continuous (varied σ) :=
    continuous_iff_continuousAt.mpr fun x => (varied_deriv σ x).continuousAt
  have hm := hg.lim_window hab hc (hr.const_mul τ)
  simp only [mul_one] at hm
  refine lim_affine hr hf hm (hg.window_pos hab).ne' fun n => ?_
  have hd := width_pos hab n
  have hq : Inside (Real.exp (-width a b n)) :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd)⟩
  exact ⟨hq, affine_approx (hg.grid a hd) hq (Real.exp_pos _) n (grid_variation hσ hτ a hd)⟩

theorem ProfileLaw.int_varied (hg : ProfileLaw s g b) (σ : ℝ) (m : ℕ) :
    Integrable (fun x => varied σ x * termProfile g m x) := by
  convert (hg.int_log m).add ((hg.int (m+1)).const_mul σ) using 1
  ext x
  simp only [varied, Pi.add_apply, logTerm, termProfile, pow_succ]
  ring

theorem ProfileLaw.varied_full (hg : ProfileLaw s g b)
    (hσ : σ ∈ Set.Icc (-1:ℝ) 1) (hτ : τ ∈ Set.Icc (0:ℝ) 1) :
    Hausdorff (exponential (centerQuot (period s)
      (profileSeries g (fun x => τ * varied σ x)))) := by
  let a (x : ℝ) := -x
  have hf : Tendsto (fun x : ℝ => windowSeries g 1 (a x) x) atTop
      (𝓝 (period s)) := by
    rw [← hg.series]
    refine (tendsto_iff_coeff_tendsto ℝ _ _ _).mpr fun m => ?_
    simpa only [profileSeries, windowSeries, coeff_mk, Pi.one_apply, one_mul, a, id_eq] using!
      intervalIntegral_tendsto_integral (hg.int m) tendsto_neg_atTop_atBot tendsto_id
  have hm : Tendsto (fun x : ℝ => windowSeries g (fun y => τ * varied σ y) (a x) x) atTop
      (𝓝 (profileSeries g (fun y => τ * varied σ y))) := by
    refine (tendsto_iff_coeff_tendsto ℝ _ _ _).mpr fun m => ?_
    simpa only [profileSeries, windowSeries, coeff_mk, mul_assoc, a, id_eq] using!
      intervalIntegral_tendsto_integral ((hg.int_varied σ m).const_mul τ)
        tendsto_neg_atTop_atBot tendsto_id
  exact lim_center_exp hf hm (by simp) ((eventually_gt_atTop 0).mono fun x hx =>
    hg.varied_window (neg_lt_self hx) hσ hτ)

def shiftCenter (F M : ℂ → ℂ) (z : ℂ) := M 0 - M z / F z

theorem taylor_center {F M : ℂ → ℂ} {P D : PS}
    (hf : AnalyticAt ℂ F 0) (hm : AnalyticAt ℂ M 0)
    (hp : taylorPS F = complexify P) (hd : taylorPS M = complexify D)
    (hc : constantCoeff P = 1) :
    taylorPS (shiftCenter F M) = complexify (centerQuot P D) := by
  have hf0 : F 0 ≠ 0 := by
    have h := congrArg constantCoeff hp
    simpa [hc, ← taylor_constant] using (show constantCoeff (taylorPS F) ≠ 0 from
      h.trans_ne (by simp [hc]))
  have hm0 : M 0 = ((constantCoeff D : ℝ):ℂ) := by
    simpa using congrArg constantCoeff hd
  have he : (fun z => M z / F z * F z) =ᶠ[𝓝 0] M :=
    (hf.continuousAt.eventually_ne hf0).mono fun _ h => div_mul_cancel₀ _ h
  have ht := taylor_congr he
  rw [taylor_mul (hm.fun_div hf hf0) hf, hp, hd] at ht
  have h0 : constantCoeff (complexify P) ≠ 0 := by simp [hc]
  have hd' : taylorPS (fun z => M z / F z) = complexify (D * P⁻¹) := by
    refine ((PowerSeries.eq_mul_inv_iff_mul_eq h0).mpr ht).trans
      ((PowerSeries.eq_mul_inv_iff_mul_eq h0).mpr ?_).symm
    rw [← map_mul, mul_assoc, PowerSeries.inv_mul_cancel P (by simp [hc]), mul_one]
  unfold shiftCenter
  rw [taylor_sub analyticAt_const (hm.fun_div hf hf0), taylor_const, hd',
    hm0, centerQuot, map_sub, complexify_C]
  simp [hc]

def varCost (s : List ℝ) (σ τ : ℝ) :=
  stieltjes volume logistic
    (fun x => τ * (varied σ x * termProfile (fullProfile s) 0 x))

def varLog (s : List ℝ) (σ τ : ℝ) := shiftCenter (periodFn s) (varCost s σ τ)

theorem UnitParams.varCost_analytic (hs : UnitParams s) (σ τ : ℝ) :
    AnalyticOnNhd ℂ (varCost s σ τ) slit :=
  axis_logistic.analytic ((hs.law.int_varied σ 0).const_mul τ)

theorem UnitParams.varLog_analytic (hs : UnitParams s) (σ τ : ℝ) :
    AnalyticOnNhd ℂ (varLog s σ τ) slit :=
  fun _ hz => analyticAt_const.fun_sub
    ((hs.varCost_analytic σ τ _ hz).fun_div (hs.period_analytic _ hz) (hs.period_ne hz))

theorem UnitParams.varCost_taylor (hs : UnitParams s) (σ τ : ℝ) :
    taylorPS (varCost s σ τ) =
      complexify (profileSeries (fullProfile s) (fun x => τ * varied σ x)) := by
  refine PowerSeries.ext fun m => ?_
  rw [varCost, axis_logistic.taylor_coeff ((hs.law.int_varied σ 0).const_mul τ),
    coeff_complexify, profileSeries, coeff_mk]
  simp only [termProfile, pow_zero, mul_one, mul_assoc]

theorem UnitParams.varLog_positive (hs : UnitParams s)
    (hσ : σ ∈ Set.Icc (-1:ℝ) 1) (hτ : τ ∈ Set.Icc (0:ℝ) 1)
    {z : ℂ} (hz : 0 < z.im) :
    0 ≤ (Complex.exp (varLog s σ τ z)).im := by
  have hp := hs.law.varied_full hσ hτ
  obtain ⟨μ, hμ⟩ := hp.measure (const_exp _ (centerQuot_zero _ _))
  have ht := taylor_center (hs.period_analytic _ zero_mem_slit)
    (hs.varCost_analytic σ τ _ zero_mem_slit)
    hs.period_taylor (hs.varCost_taylor σ τ) (period_const s)
  have he := taylor_exp (hs.varLog_analytic σ τ _ zero_mem_slit) ht (centerQuot_zero _ _)
  have ha : AnalyticOnNhd ℂ (fun z => Complex.exp (varLog s σ τ z)) slit :=
    fun _ hy => (hs.varLog_analytic σ τ _ hy).cexp
  have h := taylor_unique ha (analytic_generating μ) (he.trans hμ.taylor.symm)
    (show z ∈ slit from Or.inr hz.ne')
  exact (generating_im μ hz).trans_eq (congrArg Complex.im h.symm)

def xMoment (s : List ℝ) :=
  stieltjes volume logistic (fun x => termProfile (fullProfile s) 0 x * logistic x)

theorem UnitParams.varCost_eq (hs : UnitParams s) (σ τ : ℝ) {z : ℂ} (hz : z ∈ slit) :
    varCost s σ τ z = τ * (costFn s z + σ * xMoment s z) := by
  have hm := axis_logistic.integrable (hs.law.int_log 0) hz
  have hn := axis_logistic.integrable (axis_logistic.integrable_mul (hs.law.int 0)) hz
  rw [varCost, costFn, xMoment, stieltjes, stieltjes, stieltjes,
    ← integral_const_mul (σ:ℂ), ← integral_add hm (hn.const_mul _), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [varied, logTerm, Complex.ofReal_mul, Complex.ofReal_add]
  ring

end MirrorPeriods.Moments
