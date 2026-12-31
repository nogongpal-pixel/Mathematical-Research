module

public import MirrorPeriods.MomentsExtra.Support

/-!
# The upper half-plane sector and Pick property
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Moments

open Finset PowerSeries Filter
open scoped Topology
open MeasureTheory
open scoped Real


theorem phase_bounds {y : ℝ}
    (h : ∀ τ ∈ Set.Ioc (0:ℝ) 1, 0 ≤ Real.sin (τ*y)) : 0 ≤ y ∧ y ≤ π := by
  constructor
  · by_contra! hy
    obtain ⟨r, hl, hr⟩ := exists_between
      (max_lt (neg_neg_of_pos Real.pi_pos) hy)
    have ht := h (r/y) ⟨div_pos_of_neg_of_neg hr hy,
      (div_le_one_of_neg hy).mpr ((le_max_right _ _).trans hl.le)⟩
    rw [div_mul_cancel₀ _ hy.ne] at ht
    exact (Real.sin_neg_of_neg_of_neg_pi_lt hr ((le_max_left _ _).trans_lt hl)).not_ge ht
  by_contra! hy
  have hp := Real.pi_pos.trans hy
  obtain ⟨r, hr, hl⟩ := exists_between (lt_min (lt_add_of_pos_right π Real.pi_pos) hy)
  have ht := h (r/y) ⟨div_pos (Real.pi_pos.trans hr) hp,
    (div_le_one hp).mpr (hl.le.trans (min_le_right _ _))⟩
  rw [div_mul_cancel₀ _ hp.ne', ← Real.sin_pi_sub] at ht
  exact (Real.sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr hr)
    (by linarith only [hl.trans_le (min_le_left _ _)])).not_ge ht

variable {z : ℂ} {s : List ℝ} {τ : ℝ} {ν : ProbabilityMeasure U}

theorem int_resolv (ν : ProbabilityMeasure U) (hz : z ∈ slit) :
    Integrable (fun x : U => resolv z x) (ν:Measure U) := by
  simpa only [Pi.one_apply, Complex.ofReal_one, one_mul] using!
    axis_unit.integrable (μ := (ν:Measure U)) (f := 1) (integrable_const _) hz

theorem resolv_im_nonneg (hz : 0 < z.im) (u : U) : 0 ≤ (resolv z u).im := by
  rw [resolv_im]
  exact div_nonneg (mul_nonneg hz.le u.2.1) (Complex.normSq_nonneg _)

theorem generating_im (ν : ProbabilityMeasure U) (hz : 0 < z.im) :
    0 ≤ (generating ν z).im := by
  rw [generating_eq, im_integral (int_resolv ν (Or.inr hz.ne'))]
  exact integral_nonneg (resolv_im_nonneg hz)

theorem UnitParams.power_im (hs : UnitParams s) (hτ : τ ∈ Set.Ioc (0:ℝ) 1) (hz : 0 < z.im) :
    0 < (powerFn s τ z).im := by
  have hl : z ∈ slit := Or.inr hz.ne'
  obtain ⟨ν, hr, hh⟩ := hs.representation (τ := τ) ⟨hτ.1.le, hτ.2⟩
  rw [hh _ hl, im_integral (int_resolv ν hl)]
  refine integral_positive (int_resolv ν hl).im
    ((hs.interior hr hτ.1).mono fun x hx => ?_)
  exact pos_of_mul_pos_right (im_resolv_sign hz.ne' x.2 hx.1) hz.le

theorem q_resolv_im (z : ℂ) (x : ℝ) :
    (z * resolv z x).im = z.im / Complex.normSq (1-z*x) := by
  rw [Complex.mul_im, resolv_re, resolv_im]
  ring

theorem UnitParams.q_pick (hs : UnitParams s) (hτ : τ ∈ Set.Icc (0:ℝ) 1) (hz : 0 < z.im) :
    0 < (qFn s τ z).im := by
  have hl : z ∈ slit := Or.inr hz.ne'
  obtain ⟨ν, _, hh⟩ := hs.representation hτ
  have hi := (int_resolv ν hl).const_mul z
  rw [qFn, hh _ hl, ← integral_const_mul, im_integral hi]
  refine integral_positive hi.im (ae_of_all _ fun x => ?_)
  simpa only [RCLike.im_to_complex, q_resolv_im] using!
    div_pos hz (Complex.normSq_pos.mpr (slit_ne hl x.2))

theorem im_z_exp (z w : ℂ) :
    (z * Complex.exp w).im =
      ‖z‖ * Real.exp w.re * Real.sin (z.arg + w.im) := by
  rw [Complex.mul_im, Complex.exp_re, Complex.exp_im, Real.sin_add,
    ← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z]
  ring

theorem UnitParams.sector (hs : UnitParams s) (hz : 0 < z.im) :
    0 < (logFn s z).im ∧ (logFn s z).im < π - z.arg := by
  have hi (r : ℝ) (hr : r ∈ Set.Ioc (0:ℝ) 1) : 0 < Real.sin (r * (logFn s z).im) := by
    have h := hs.power_im hr hz
    rw [powerFn, Complex.exp_im, Complex.im_ofReal_mul] at h
    exact pos_of_mul_pos_right h (Real.exp_pos _).le
  have h0 := (phase_bounds (fun r hr => (hi r hr).le)).1
  have hp : 0 < (logFn s z).im :=
    h0.lt_of_ne (fun he => (hi 1 ⟨one_pos, le_rfl⟩).ne' (by rw [← he, mul_zero, Real.sin_zero]))
  refine ⟨hp, ?_⟩
  by_contra! h
  have ht : (π-z.arg)/(logFn s z).im ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(div_pos (sub_pos.mpr (Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne'))) hp).le,
      (div_le_one hp).mpr h⟩
  have hq := hs.q_pick ht hz
  rw [qFn, powerFn, im_z_exp, Complex.im_ofReal_mul, div_mul_cancel₀ _ hp.ne',
    add_sub_cancel, Real.sin_pi, mul_zero] at hq
  exact (lt_irrefl _ hq)

variable {w : ℂ}

theorem re_product_resolv (hz : z.re < 1) (hw : w.re < 1) (hs : z.im * w.im ≤ 0)
    (u : U) : 0 < (resolv z u * resolv w u).re := by
  rw [Complex.mul_re]
  refine sub_pos.mpr (lt_of_le_of_lt ?_ (mul_pos (re_resolv_pos hz u.2)
    (re_resolv_pos hw u.2)))
  rw [resolv_im, resolv_im, div_mul_div_comm, mul_mul_mul_comm]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hs (mul_self_nonneg _))
    (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))

theorem im_product_resolv (hz : z.re < 1) (hw : w.re < 1) (hs : 0 < z.im * w.im)
    (u : U) (hu : 0 < (u:ℝ)) : 0 < z.im * (resolv z u * resolv w u).im := by
  rw [Complex.mul_im, mul_add, mul_left_comm, ← mul_assoc z.im]
  have hi : z.im ≠ 0 := left_ne_zero_of_mul hs.ne'
  refine add_pos (mul_pos (re_resolv_pos hz u.2) ?_)
    (mul_pos (im_resolv_sign hi u.2 hu) (re_resolv_pos hw u.2))
  rw [resolv_im, ← mul_div_assoc, ← mul_assoc]
  exact div_pos (mul_pos hs hu) (Complex.normSq_pos.mpr (slit_ne (Or.inl hw) u.2))

theorem product_integrable (ν : ProbabilityMeasure U) (hz : z ∈ slit) (hw : w ∈ slit) :
    Integrable (fun u : U => resolv z u * resolv w u) (ν:Measure U) :=
  int_U ν (((resolv_cont hz).comp_continuous continuous_subtype_val
    (fun u => u.2)).mul ((resolv_cont hw).comp_continuous continuous_subtype_val
      (fun u => u.2)))

theorem product_ne (hi : ∀ᵐ x : U ∂(ν:Measure U), 0 < (x:ℝ) ∧ (x:ℝ) < 1)
    (hz : z.re < 1) (hw : w.re < 1) :
    (∫ u : U, resolv z u * resolv w u ∂ν) ≠ 0 := by
  have hp := product_integrable ν (Or.inl hz) (Or.inl hw)
  rcases le_or_gt (z.im*w.im) 0 with hs | hs
  · have h := integral_positive hp.re (ae_of_all _ (re_product_resolv hz hw hs))
    intro he
    rw [integral_re hp, he, map_zero] at h
    exact lt_irrefl _ h
  have h := integral_positive (hp.im.const_mul z.im)
    (hi.mono fun u hu => im_product_resolv hz hw hs u hu.1)
  intro he
  rw [integral_const_mul, integral_im hp, he, map_zero, mul_zero] at h
  exact lt_irrefl _ h

theorem UnitParams.q_difference (hs : UnitParams s) (hr : Represents (powerMap s τ) ν)
    (hz : z ∈ slit) (hw : w ∈ slit) :
    qFn s τ z - qFn s τ w = (z-w) * ∫ u : U, resolv z u * resolv w u ∂ν := by
  rw [qFn, qFn, hs.power_integral hr hz, hs.power_integral hr hw, ← integral_const_mul,
    ← integral_const_mul, ← integral_const_mul, ← integral_sub
      ((int_resolv ν hz).const_mul z) ((int_resolv ν hw).const_mul w)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [resolv]
  have hm : 1 - (↑(u:ℝ):ℂ) * w ≠ 0 := by
    simpa only [mul_comm] using slit_ne hw u.2
  field_simp [slit_ne hz u.2, slit_ne hw u.2, hm]
  ring

/-- Univalence for every positive power in the sharp range. -/
theorem UnitParams.q_univalent (hs : UnitParams s) (hτ : τ ∈ Set.Ioc (0:ℝ) 1) :
    Set.InjOn (qFn s τ) {z | z.re < 1} := by
  obtain ⟨ν, hr⟩ := (hs.sharp_measure (τ := τ)).mpr ⟨hτ.1.le, hτ.2⟩
  intro z hz w hw he
  have ht := hs.q_difference hr (z := z) (w := w) (Or.inl hz) (Or.inl hw)
  rw [he, sub_self, eq_comm, mul_eq_zero] at ht
  exact sub_eq_zero.mp (ht.resolve_right (product_ne (hs.interior hr hτ.1) hz hw))

theorem scale_taylor {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (c : ℂ) :
    taylorPS (fun z => f (c*z)) = rescale c (taylorPS f) := by
  refine PowerSeries.ext fun n => ?_
  have he : iteratedDeriv n (fun z => f (c*z)) 0 = c^n * iteratedDeriv n f 0 := by
    induction n generalizing f with
    | zero => simp
    | succ n ih =>
    have hc : Tendsto (fun z : ℂ => c*z) (𝓝 0) (𝓝 0) :=
      by simpa using (show Tendsto id (𝓝 (0:ℂ)) (𝓝 0) from tendsto_id).const_mul c
    have hd : deriv (fun z => f (c*z)) =ᶠ[𝓝 0] fun z => c * deriv f (c*z) := by
      filter_upwards [hc.eventually hf.eventually_analyticAt] with z hz
      simpa only [mul_one, mul_comm c (deriv f (c*z))] using!
        (hz.differentiableAt.hasDerivAt.comp z ((hasDerivAt_id' z).const_mul c)).deriv
    rw [iteratedDeriv_succ', hd.iteratedDeriv_eq, iteratedDeriv_const_mul_field,
      ih hf.deriv, iteratedDeriv_succ', pow_succ', mul_assoc]
  rw [coeff_rescale, coeff_taylor, coeff_taylor, he, mul_div_assoc]

/-- The analytic canonical coordinate with the arithmetic rescaling from Section 1. -/
def arithmeticQ (ns : List ℕ) (z : ℂ) :=
  z * powerFn (parameters ns) 1 (scaleN ns * z)

variable {ns : List ℕ}

theorem Admissible.unitParams (hn : Admissible ns) : UnitParams (parameters ns) := by
  obtain ⟨a, ha⟩ := hn.balanced.mem
  exact ⟨List.ne_nil_of_mem ha, hn.balanced.inside⟩

theorem Admissible.analytic (hn : Admissible ns) :
    AnalyticOnNhd ℂ (arithmeticQ ns) {z | z.re < 1 / scaleN ns} := by
  intro z hz
  have hm : (scaleN ns:ℂ) * z ∈ slit := Or.inl (by
    rw [Complex.re_ofReal_mul]
    exact (lt_div_iff₀' hn.scale_pos).mp hz)
  exact analyticAt_id.fun_mul
    ((hn.unitParams.power_analytic 1 _ hm).comp (analyticAt_const.fun_mul analyticAt_id))

theorem Admissible.taylor (hn : Admissible ns) :
    taylorPS (arithmeticQ ns) = complexify (qN ns) := by
  have hf := hn.unitParams.power_analytic 1 _ zero_mem_slit
  have ha : AnalyticAt ℂ (fun z => powerFn (parameters ns) 1 ((scaleN ns : ℂ)*z)) 0 :=
    (hn.unitParams.power_analytic 1 _ (by simpa using zero_mem_slit :
      (scaleN ns:ℂ) * 0 ∈ slit)).comp (analyticAt_const.fun_mul analyticAt_id)
  have he := taylor_mul analyticAt_id ha
  change taylorPS (arithmeticQ ns) = _ at he
  rw [he, taylor_id, scale_taylor hf, hn.unitParams.power_taylor, powerMap_one,
    qN, canonical_eq, map_mul, show complexify X = X from map_X _]
  refine congrArg (X * ·) (PowerSeries.ext fun n => ?_)
  simp [coeff_rescale]

theorem Admissible.univalent (hn : Admissible ns) :
    Set.InjOn (arithmeticQ ns) {z | z.re < 1 / scaleN ns} := by
  intro z hz w hw h
  have scale (y : ℂ) (hy : y.re < 1 / scaleN ns) : ((scaleN ns:ℂ) * y).re < 1 := by
    simpa only [Complex.re_ofReal_mul, ← lt_div_iff₀' hn.scale_pos] using hy
  have hp : (scaleN ns : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.scale_pos.ne'
  refine mul_left_cancel₀ hp (hn.unitParams.q_univalent (τ := 1) ⟨one_pos, le_rfl⟩
    (scale z hz) (scale w hw) ?_)
  simpa only [qFn, arithmeticQ, mul_assoc] using!
    congrArg (fun y => (scaleN ns:ℂ) * y) h

end MirrorPeriods.Moments
