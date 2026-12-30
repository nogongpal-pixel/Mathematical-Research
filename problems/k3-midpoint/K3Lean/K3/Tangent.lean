import K3.Corner

/-! The two tangential asymptotics at the limiting midpoint. We first
work with the dual variable, then invert the slope and recover the
original potential by the partial Legendre identity. -/
open Filter Set
open scoped Topology Real
noncomputable section
namespace K3.Partial

theorem tangent_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ v in 𝓝[>] (0:ℝ),
      |S 0 v - (-(2/π) * v * Real.log v)| ≤ C * v := by
  obtain ⟨G,hd,he⟩ := continuation
  have hmid : (0:ℝ) ∈ Ioo (-width) width := ⟨neg_neg_of_pos width_pos,width_pos⟩
  have h0 : (0:ℂ) ∈ side := ⟨⟨le_rfl,by norm_num⟩,hmid⟩
  have hi : (0:ℂ) ∈ rectangle := ⟨by norm_num,hmid⟩
  have ho : IsOpen rectangle := isOpen_Ioo.reProdIm isOpen_Ioo
  have hz : (G 0).im = 0 := by
    rw [he _ h0, regular, LogField.zero, sub_zero, Rectangular.field_im]
    exact inv_zero I_zero
  obtain ⟨C,hC,h⟩ := (hd.differentiableAt (ho.mem_nhds hi)).isBigO_sub.exists_nonneg
  have ht : Tendsto (fun v : ℝ => (v:ℂ) * Complex.I) (𝓝[>] 0) (𝓝 0) := by
    simpa using! ((Complex.continuous_ofReal.mul (continuous_const (y := Complex.I))).continuousWithinAt
      (x := 0) (s := Ioi 0)).tendsto
  refine ⟨C,hC,?_⟩
  filter_upwards [Ioo_mem_nhdsGT width_pos,ht.eventually h.bound] with v hv h₂
  have hm : (v:ℂ) * Complex.I ∈ side := by
    refine ⟨by norm_num, ?_⟩
    simpa using (show v ∈ Ioo (-width) width from
      ⟨(neg_neg_of_pos width_pos).trans hv.1,hv.2⟩)
  have ha := (Complex.abs_im_le_norm (G ((v:ℂ) * Complex.I) - G 0)).trans h₂
  rw [Complex.sub_im,hz,sub_zero,sub_zero, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_of_nonneg hv.1.le, he _ hm, regular, Complex.sub_im,
    Rectangular.field_im, LogField.axis_im] at ha
  simpa using ha

private theorem tangent_cont : ContinuousWithinAt (fun v => -W 0 v) (Ici 0) 0 := by
  have h : (0:ℝ) ∈ Ioo (-width) width := ⟨neg_neg_of_pos width_pos,width_pos⟩
  exact (W_v I_zero h).neg.continuousAt.continuousWithinAt

private theorem tangent_diff :
    ∀ᶠ v in 𝓝[>] (0:ℝ), HasDerivAt (fun w => -W 0 w) (S 0 v) v := by
  filter_upwards [Ioo_mem_nhdsGT width_pos] with v hv
  have h : v ∈ Ioo (-width) width := ⟨(neg_neg_of_pos width_pos).trans hv.1,hv.2⟩
  exact (W_v I_zero h).neg.congr_deriv (neg_neg _)

theorem tangent_log_limit :
    Tendsto (fun v => (W 0 v-W 0 0)/(v^2*Real.log v))
      (𝓝[>] 0) (𝓝 (1/π)) := by
  have h := (LogAsymptotic.limit tangent_cont tangent_diff tangent_error).neg
  simpa only [← neg_div, neg_sub, neg_neg, neg_sub_neg] using h

private theorem log_top : Tendsto (fun v : ℝ => Real.log (1/v)) (𝓝[>] 0) atTop := by
  simpa only [one_div] using! Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

theorem S_log_limit :
    Tendsto (fun v => S 0 v / (v * Real.log (1/v))) (𝓝[>] (0:ℝ)) (𝓝 (2/π)) := by
  obtain ⟨C,hC,h⟩ := tangent_error
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h,self_mem_nhdsWithin,log_top.eventually
    (eventually_gt_atTop (C/ε))] with v hv (hp : 0 < v) ht
  have hl : 0 < Real.log (1/v) := (div_nonneg hC hε.le).trans_lt ht
  have hc := (div_lt_iff₀ hε).mp ht
  have hd := mul_pos hp hl
  rw [Real.dist_eq,div_sub' hd.ne',abs_div, abs_of_pos hd,div_lt_iff₀ hd]
  rw [show v * Real.log (1/v) * (2/π) = -(2/π)*v*Real.log v by
    rw [one_div, Real.log_inv]; ring]
  exact hv.trans_lt ((mul_lt_mul_of_pos_right hc hp).trans_eq (by ring))

/-- Changing from the tangential slope v to the coordinate s = S(0,v)
does not change the leading logarithm. -/
theorem S_ratio_limit :
    Tendsto (fun v : ℝ => Real.log (1 / S 0 v) / Real.log (1 / v))
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
  let Q (v : ℝ) := S 0 v / (v * Real.log (1 / v))
  have hQ : Tendsto Q (𝓝[>] 0) (𝓝 (2/π)) := S_log_limit
  have h2 : (0:ℝ) < 2/π := by positivity
  have hz := (hQ.log h2.ne').div_atTop log_top
  have h : Tendsto (fun z : ℝ => Real.log z / z) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hm := h.comp log_top
  have ht := ((tendsto_const_nhds (x := (1:ℝ))).sub hz).sub hm
  rw [sub_zero,sub_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin,log_top.eventually (eventually_gt_atTop 0),
    hQ.eventually (lt_mem_nhds h2)] with v (hp : 0 < v) (hl : 0 < Real.log (1/v)) (hq : 0 < Q v)
  have hs : 0 < S 0 v := (div_pos_iff_of_pos_right (mul_pos hp hl)).mp hq
  change 1 - Real.log (Q v) / Real.log (1/v) -
    Real.log (Real.log (1/v)) / Real.log (1/v) = _
  unfold Q
  rw [Real.log_div hs.ne' (mul_pos hp hl).ne', Real.log_mul hp.ne' hl.ne',
    one_div (S 0 v), Real.log_inv, one_div v, Real.log_inv]
  rw [one_div v, Real.log_inv] at hl
  have hne : Real.log v ≠ 0 := (neg_pos.mp hl).ne
  field_simp
  ring

private theorem tangent_change {v s : ℝ} (hv : 0 < v) (hl : 0 < Real.log (1/v))
    (hs : 0 < s) (he : S 0 v = s) :
    ((S 0 v / (v * Real.log (1/v)) - (W 0 v - W 0 0) / (v^2 * Real.log v)) /
      (S 0 v / (v * Real.log (1/v)))^2) * (Real.log (1 / S 0 v) / Real.log (1/v)) =
      (Chart.F 0 s - Chart.F 0 0) * Real.log (1/s) / s^2 := by
  unfold W
  rw [he, inv_zero I_zero, zero_mul, sub_zero, one_div v, Real.log_inv]
  rw [one_div v, Real.log_inv] at hl
  have hl' := (neg_pos.mp hl).ne
  field_simp
  ring

theorem v_tendsto : Tendsto (Chart.v 0) (𝓝[>] 0) (𝓝[>] 0) := by
  have hc : Continuous (Chart.v 0) := by
    have h : Continuous (fun s : ℝ => ((0:ℝ),s)) := continuous_const.prodMk continuous_id
    simpa only [Function.comp_def] using Chart.v_cont.comp h
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h := (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    rw [Chart.v_zero Chart.good_zero] at h
    exact h
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/8)] with s hs
  exact Chart.v_pos ⟨I_zero, (by linarith only [hs.1] : -(1/8:ℝ) ≤ s), hs.2.le⟩ hs.1

theorem S_v_eventually : ∀ᶠ s in 𝓝[>] (0:ℝ), S 0 (Chart.v 0 s) = s := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/8),
    v_tendsto.eventually (Ioo_mem_nhdsGT width_pos)] with s hs hv
  have hv' : Chart.v 0 s ∈ band width :=
    ⟨(neg_neg_of_pos width_pos).le.trans (le_of_lt hv.1),hv.2.le⟩
  apply (slopes.inc 0 I_zero).injOn (valid I_zero _).2
    (show s ∈ J from ⟨by linarith only [hs.1],hs.2.le⟩)
  exact solve I_zero hv'

/-- Logarithmic flattening of the original tangential trace. -/
theorem tangent_F_limit :
    Tendsto (fun s : ℝ => (Chart.F 0 s - Chart.F 0 0) * Real.log (1/s) / s^2)
      (𝓝[>] 0) (𝓝 (π/4)) := by
  have ht := (((S_log_limit.sub tangent_log_limit).div
    (S_log_limit.pow 2) (by positivity)).mul S_ratio_limit).comp v_tendsto
  rw [show ((2/π-1/π)/(2/π)^2)*1 = π/4 by
    have hp := Real.pi_ne_zero
    field_simp
    ring] at ht
  apply ht.congr'
  filter_upwards [S_v_eventually,self_mem_nhdsWithin,
    v_tendsto.eventually self_mem_nhdsWithin,
    (log_top.comp v_tendsto).eventually (eventually_gt_atTop 0)] with s he hs hv hl
  exact tangent_change hv hl hs he

/-- Tangential slope of the original potential in the source coordinate. -/
theorem tangent_v_limit :
    Tendsto (fun s : ℝ => Chart.v 0 s * Real.log (1/s) / s)
      (𝓝[>] 0) (𝓝 (π/2)) := by
  have ht := (S_ratio_limit.div S_log_limit (by positivity)).comp v_tendsto
  rw [show 1 / (2 / π) = π / 2 by rw [one_div, inv_div]] at ht
  apply ht.congr'
  filter_upwards [S_v_eventually,self_mem_nhdsWithin,
    v_tendsto.eventually self_mem_nhdsWithin,
    (log_top.comp v_tendsto).eventually (eventually_gt_atTop 0)]
      with s he (hs : 0 < s) (hv : 0 < Chart.v 0 s) (hl : 0 < Real.log (1 / Chart.v 0 s))
  simp only [Function.comp_apply,Pi.div_apply,he]
  field_simp

/-- The unscaled K3 limit along the edge has coefficient π/2. -/
theorem tangent_potential_limit :
    Tendsto (fun s : ℝ =>
      (Convergence.limitPotential (Chart.bary 0 s) - limitWeight) * Real.log (1/s) / s^2)
      (𝓝[>] 0) (𝓝 (π/2)) := by
  have ht := tangent_F_limit.const_mul 2
  rw [show 2 * (π/4) = π/2 by ring] at ht
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/8)] with s hs
  have hg : Chart.good 0 s := ⟨I_zero, by linarith only [hs.1], hs.2.le⟩
  rw [Chart.F_zero,Chart.F,Chart.x_eq hg]
  ring

end K3.Partial
