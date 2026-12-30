import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Integrating a one-sided logarithmic expansion by the mean value theorem.
Only continuity of the primitive at zero is needed there. -/
noncomputable section
open Set Filter
open scoped Topology
namespace K3.LogAsymptotic

variable {f d : ℝ → ℝ} {C c : ℝ}

/-- Cauchy's mean value theorem against the square gives the factor 1/2
without needing continuity of the derivative. -/
theorem quadratic_bound (hc : ContinuousWithinAt f (Ici 0) 0)
    (hd : ∀ᶠ x in 𝓝[>] (0:ℝ), HasDerivAt f (d x) x)
    (he : ∀ᶠ x in 𝓝[>] (0:ℝ), |d x| ≤ C * x) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), |f x - f 0| ≤ C/2 * x^2 := by
  obtain ⟨δ,hδ,hI⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hd.and he)
  filter_upwards [Ioo_mem_nhdsGT hδ] with x hx
  have hD (y : ℝ) (hy : y ∈ Ioc 0 x) : HasDerivAt f (d y) y ∧ |d y| ≤ C*y :=
    hI ⟨hy.1,hy.2.trans_lt hx.2⟩
  have hfc : ContinuousOn f (Icc 0 x) := by
    intro y hy
    rcases hy.1.eq_or_lt with h|h
    · subst y
      exact hc.mono Icc_subset_Ici_self
    · exact (hD y ⟨h,hy.2⟩).1.continuousAt.continuousWithinAt
  have hsq (y : ℝ) : HasDerivAt (fun t : ℝ => t^2) (2*y) y := by
    simpa using! (hasDerivAt_id' y).pow 2
  obtain ⟨y,hy,h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f d hx.1 hfc
    (fun y hy => (hD y (Ioo_subset_Ioc_self hy)).1)
    (fun t => t^2) (fun t => 2*t) (by fun_prop) (fun y _ => hsq y)
  rw [zero_pow (by decide : 2 ≠ 0),sub_zero] at h
  have hh := congrArg abs h
  rw [abs_mul, abs_mul,abs_of_nonneg (sq_nonneg x),
    abs_of_pos (mul_pos (by norm_num : (0:ℝ) < 2) hy.1)] at hh
  apply le_of_mul_le_mul_right _ hy.1
  linarith only [hh,mul_le_mul_of_nonneg_left (hD y (Ioo_subset_Ioc_self hy)).2 (sq_nonneg x)]

def lead (c x : ℝ) := c*x^2*Real.log x

theorem continuous_lead (c : ℝ) : Continuous (lead c) := by
  rw [show lead c = (fun x => (c*x)*(x*Real.log x)) by funext x; unfold lead; ring]
  exact (continuous_const.mul continuous_id).mul Real.continuous_mul_log

theorem deriv_lead (c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (lead c) (2*c*x*Real.log x + c*x) x := by
  rw [show lead c = (fun x => (c*x)*(x*Real.log x)) by funext x; unfold lead; ring]
  convert ((hasDerivAt_id' x).const_mul c).mul (Real.hasDerivAt_mul_log hx.ne') using 1
  ring

theorem integrate (hc : ContinuousWithinAt f (Ici 0) 0)
    (hd : ∀ᶠ x in 𝓝[>] (0:ℝ), HasDerivAt f (d x) x)
    (he : ∀ᶠ x in 𝓝[>] (0:ℝ), |d x - 2*c*x*Real.log x| ≤ C*x) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), |f x - f 0 - c*x^2*Real.log x| ≤ (C+|c|)/2*x^2 := by
  let e (x : ℝ) := d x - (2*c*x*Real.log x + c*x)
  have hD : ∀ᶠ x in 𝓝[>] (0:ℝ), HasDerivAt (fun t => f t - lead c t) (e x) x := by
    filter_upwards [hd,self_mem_nhdsWithin] with x hx hp
    exact hx.sub (deriv_lead c hp)
  have hE : ∀ᶠ x in 𝓝[>] (0:ℝ), |e x| ≤ (C + |c|)*x := by
    filter_upwards [he,self_mem_nhdsWithin] with x hx hp
    unfold e
    rw [← sub_sub,add_mul]
    refine (abs_sub _ _).trans (add_le_add hx ?_)
    rw [abs_mul,abs_of_pos (show 0 < x from hp)]
  have h := quadratic_bound (hc.sub (continuous_lead c).continuousWithinAt) hD hE
  filter_upwards [h] with x hx
  simpa only [Pi.sub_apply,lead,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,sub_zero,
    sub_right_comm (f x) (c*x^2*Real.log x) (f 0)] using hx

theorem limit_of_bound {B : ℝ} (hB : 0 ≤ B)
    (he : ∀ᶠ x in 𝓝[>] (0:ℝ), |f x - f 0 - c*x^2*Real.log x| ≤ B*x^2) :
    Tendsto (fun x => (f x - f 0)/(x^2*Real.log x)) (𝓝[>] 0) (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [he,self_mem_nhdsWithin,Real.tendsto_log_nhdsGT_zero.eventually
    (eventually_lt_atBot (-(B/ε)))] with x hx (hp : 0 < x) hl
  have hn : Real.log x < 0 := hl.trans_le (neg_nonpos.mpr (div_nonneg hB hε.le))
  have hb : B < |Real.log x| * ε := by
    apply (div_lt_iff₀ hε).mp
    rw [abs_of_neg hn]
    exact lt_neg.mpr hl
  have hd : x^2*Real.log x ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne') hn.ne
  rw [Real.dist_eq,show (f x-f 0)/(x^2*Real.log x) - c =
      (f x-f 0-c*x^2*Real.log x)/(x^2*Real.log x) by
        rw [div_sub' hd]; ring, abs_div,div_lt_iff₀ (abs_pos.mpr hd),
      abs_mul,abs_of_pos (pow_pos hp 2)]
  exact hx.trans_lt ((mul_lt_mul_of_pos_right hb (pow_pos hp 2)).trans_eq (by ring))

theorem bound (hc : ContinuousWithinAt f (Ici 0) 0)
    (hd : ∀ᶠ x in 𝓝[>] (0:ℝ), HasDerivAt f (d x) x)
    (he : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝[>] (0:ℝ),
      |d x - (-(2/Real.pi)*x*Real.log x)| ≤ C*x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ x in 𝓝[>] (0:ℝ),
      |f x - f 0 - (-(1/Real.pi)*x^2*Real.log x)| ≤ B*x^2 := by
  obtain ⟨C,hC,h⟩ := he
  refine ⟨(C+|-(1/Real.pi)|)/2,by positivity,integrate hc hd ?_⟩
  rwa [show 2 * -(1/Real.pi) = -(2/Real.pi) by ring]

theorem limit (hc : ContinuousWithinAt f (Ici 0) 0)
    (hd : ∀ᶠ x in 𝓝[>] (0:ℝ), HasDerivAt f (d x) x)
    (he : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝[>] (0:ℝ),
      |d x - (-(2/Real.pi)*x*Real.log x)| ≤ C*x) :
    Tendsto (fun x => (f x-f 0)/(x^2*Real.log x)) (𝓝[>] 0) (𝓝 (-(1/Real.pi))) := by
  obtain ⟨B,hB,h⟩ := bound hc hd he
  exact limit_of_bound hB h

end K3.LogAsymptotic
