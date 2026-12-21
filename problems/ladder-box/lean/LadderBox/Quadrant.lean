import LadderBox.DoubleBoundary
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! One-dimensional subtractions for the iterated double boundary. -/
namespace LadderBox.Double
noncomputable section
open MeasureTheory Real Set Filter Topology

def ratio (a t : ℝ) := (a+t)/(1+t)
def cut (F : ℝ → ℝ) (a t : ℝ) := (F (ratio a t) - if t < 1 then F a else 0) / t
def firstD (a t : ℝ) := if t < 1 then -1/(a*(a+t)) else 1/(t*(a+t))

theorem firstD_integral {a : ℝ} (ha : 0 < a) :
    IntegrableOn (firstD a) (Ioi 0) ∧ (∫ t in Ioi (0 : ℝ), firstD a t) = log a/a := by
  have dl : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => -log (a+s)/a)
      (-1/(a*(a+t))) t := by
    intro t ht
    have ht' := ht.1
    convert ((((hasDerivAt_id' t).const_add a).log (by dsimp; positivity)).neg.div_const a) using 1
    field_simp
  have il : IntervalIntegrable (fun t => -1/(a*(a+t))) volume 0 1 :=
    (show ContinuousOn (fun t => -1/(a*(a+t))) (uIcc 0 1) by
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_const.div (continuousOn_const.mul
        (continuousOn_const.add continuousOn_id)) fun _ ht =>
          (mul_pos ha (add_pos_of_pos_of_nonneg ha ht.1)).ne').intervalIntegrable
  have low : EqOn (firstD a) (fun t => -1/(a*(a+t))) (Ioo 0 1) :=
    fun _ ht => if_pos ht.2
  have ilow : IntegrableOn (firstD a) (Ioc 0 1) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mpr
      ((il.1.mono_set Ioo_subset_Ioc_self).congr_fun low.symm measurableSet_Ioo)
  have dh : ∀ t ∈ Ici (1 : ℝ), HasDerivAt (fun s => (log s - log (a+s))/a)
      (firstD a t) t := by
    intro t ht
    have ht' : 0 < t := lt_of_lt_of_le zero_lt_one ht
    rw [firstD, if_neg (not_lt.mpr ht)]
    convert ((hasDerivAt_log ht'.ne').sub
      (((hasDerivAt_id' t).const_add a).log (by dsimp; positivity))).div_const a using 1
    field_simp
    ring
  have lim : Tendsto (fun s => (log s - log (a+s))/a) atTop (𝓝 0) := by
    have hl : Tendsto (fun s : ℝ => 1+a/s) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := a)).div_atTop tendsto_id).const_add 1
    have hh := ((hl.log one_ne_zero).neg.div_const a)
    simp only [log_one, neg_zero, zero_div] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    rw [show 1+a/s = (a+s)/s by field_simp; ring,
      log_div (by positivity) hs.ne', neg_sub]
  have ihigh := integrableOn_Ioi_deriv_of_nonneg' dh (fun t ht => by
    have ht' : 0 < t := lt_trans zero_lt_one ht
    rw [firstD, if_neg (not_lt.mpr (le_of_lt ht))]
    positivity) lim
  have v := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (fun _ ht => (dl _ ht).continuousAt.continuousWithinAt)
    (fun t ht => dl t (Ioo_subset_Icc_self ht)) il
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at v
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union Ioc_disjoint_Ioi_same
    measurableSet_Ioi ilow ihigh, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo low, v, integral_Ioi_of_hasDerivAt_of_tendsto' dh ihigh lim]
  exact ⟨ilow.union ihigh, by rw [log_one, add_zero]; ring⟩

private theorem uniform_integral {a : ℝ} (ha : 0 < a)
    (F D : ℝ → ℝ → ℝ) (hf : ∀ x, Measurable (F x)) (hd : Measurable (D a))
    (h₁ : ∀ t : ℝ, 0 < t → F 1 t = 0)
    (der : ∀ t : ℝ, 0 < t → ∀ x : ℝ, 0 < x → HasDerivAt (F · t) (D x t) x)
    (hb : ∀ l u : ℝ, 0 < l → l ≤ 1 → 1 ≤ u → ∃ g, IntegrableOn g (Ioi (0 : ℝ)) ∧
      ∀ t : ℝ, 0 < t → ∀ x ∈ Icc l u, ‖D x t‖ ≤ g t) :
    IntegrableOn (F a) (Ioi 0) ∧ IntegrableOn (D a) (Ioi 0) ∧
    HasDerivAt (fun x => ∫ t in Ioi (0 : ℝ), F x t) (∫ t in Ioi (0 : ℝ), D a t) a := by
  let l := min (a/2) 1
  let u := 2*a+1
  have hl : 0 < l := lt_min (by positivity) zero_lt_one
  have h₁' : (1 : ℝ) ∈ Icc l u := ⟨min_le_right _ _, by unfold u; linarith⟩
  have hs : Metric.ball a (a/2) ⊆ Icc l u := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    exact ⟨(min_le_left _ _).trans (by linarith), by unfold u; linarith⟩
  obtain ⟨g, ig, bg⟩ := hb l u hl h₁'.1 h₁'.2
  have hi : IntegrableOn (F a) (Ioi 0) := by
    refine (ig.integrable.mul_const ‖a-1‖).mono' (hf a).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h := (convex_Icc l u).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := (F · t)) (f' := (D · t))
      (fun x hx => (der t ht x (hl.trans_le hx.1)).hasDerivWithinAt)
      (bg t ht) h₁' (hs (Metric.mem_ball_self (by positivity)))
    simpa only [h₁ t ht, sub_zero] using h
  exact ⟨hi, hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (show 0 < a/2 by positivity) (Eventually.of_forall fun x => (hf x).aestronglyMeasurable)
    hi hd.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono
      (fun t ht x hx => bg t ht x (hs hx))) ig ((ae_restrict_mem measurableSet_Ioi).mono
      (fun t ht x hx => der t ht x (hl.trans_le (hs hx).1)))⟩

private theorem mono_firstD {l x t : ℝ} (hl : 0 < l) (hx : l ≤ x) (ht : 0 < t) :
    ‖firstD x t‖ ≤ ‖firstD l t‖ := by
  have hp := hl.trans_le hx
  unfold firstD
  by_cases h : t < 1
  · simp only [if_pos h, Real.norm_eq_abs, abs_div, abs_neg, abs_one,
      abs_of_pos (by positivity : 0 < x*(x+t)), abs_of_pos (by positivity : 0 < l*(l+t))]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  · simp only [if_neg h, Real.norm_eq_abs, abs_div, abs_one,
      abs_of_pos (by positivity : 0 < t*(x+t)), abs_of_pos (by positivity : 0 < t*(l+t))]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)

def qlog (x : ℝ) := log x ^ 2 / 2
def secondD (a t : ℝ) := firstD a t *
  (if t < 1 then log a + a/t * (log a - log (ratio a t)) else log (ratio a t))

theorem ratio_pos {a t : ℝ} (ha : 0 < a) (ht : 0 < t) : 0 < ratio a t :=
  div_pos (add_pos ha ht) (add_pos zero_lt_one ht)

private theorem ratio_der {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (fun x => log (ratio x t)) (1/(a+t)) a := by
  convert ((((hasDerivAt_id' a).add_const t).div_const (1+t)).log (ratio_pos ha ht).ne') using 1
  field_simp

private theorem cut_der {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (fun x => cut log x t) (firstD a t) a ∧
    HasDerivAt (fun x => cut qlog x t) (secondD a t) a := by
  have hl := ratio_der ha ht
  have hq := (hl.pow 2).div_const 2
  have hl' := Real.hasDerivAt_log ha.ne'
  have hq' := (hl'.pow 2).div_const 2
  by_cases h : t < 1
  · simp only [firstD, secondD, cut, qlog, if_pos h]
    constructor
    · convert ((hl.sub hl').div_const t) using 1
      field_simp
      ring
    · convert ((hq.sub hq').div_const t) using 1
      field_simp
      ring
  · simp only [firstD, secondD, cut, qlog, if_neg h, sub_zero]
    constructor
    · convert hl.div_const t using 1
      field_simp
    · convert hq.div_const t using 1
      field_simp
      ring

private theorem cut_meas {f : ℝ → ℝ} (hf : Measurable f) (a : ℝ) : Measurable (cut f a) :=
  ((hf.comp ((measurable_const.add measurable_id).div (measurable_const.add measurable_id))).sub
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)).div measurable_id

private theorem fd_meas (a : ℝ) : Measurable (firstD a) :=
  Measurable.ite measurableSet_Iio
    (measurable_const.div (measurable_const.mul (measurable_const.add measurable_id)))
    (measurable_const.div (measurable_id.mul (measurable_const.add measurable_id)))

theorem cut_log {a : ℝ} (ha : 0 < a) :
    IntegrableOn (cut log a) (Ioi 0) ∧ (∫ t in Ioi (0 : ℝ), cut log a t) = qlog a := by
  have h (x : ℝ) (hx : 0 < x) := uniform_integral hx (cut log) firstD (cut_meas measurable_log)
    (fd_meas x) (fun t ht => by simp [cut, ratio, (add_pos zero_lt_one ht).ne'])
    (fun _ ht _ hy => (cut_der hy ht).1)
    (fun l _ hl _ _ => ⟨(fun t => ‖firstD l t‖), (firstD_integral hl).1.integrable.norm,
      fun _ ht _ hy => mono_firstD hl hy.1 ht⟩)
  have dh (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun y => (∫ t in Ioi (0 : ℝ), cut log y t) - qlog y) 0 x := by
    have hh := (h x hx).2.2
    rw [(firstD_integral hx).2] at hh
    convert hh.sub (((hasDerivAt_log hx.ne').pow 2).div_const 2) using 1
    field_simp
    ring
  have hc : (∫ t in Ioi (0 : ℝ), cut log a t) - qlog a =
      (∫ t in Ioi (0 : ℝ), cut log 1 t) - qlog 1 :=
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun t ht => (dh t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (dh t ht).deriv) ha (show (0 : ℝ) < 1 from zero_lt_one)
  have hz : (∫ t in Ioi (0 : ℝ), cut log 1 t) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero (fun t ht => by
      simp [cut, ratio, (add_pos zero_lt_one (show 0 < t from ht)).ne'])
  exact ⟨(h a ha).1, sub_eq_zero.mp (hc.trans (by simp [hz, qlog]))⟩

private theorem ratio_log_bound {l u x : ℝ} (hl : 0 < l) (hx : x ∈ Icc l u) :
    ‖log x‖ ≤ |log l| + |log u| := by
  rw [norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [log_le_log hl hx.1, neg_le_abs (log l), abs_nonneg (log u)],
    by linarith [log_le_log (hl.trans_le hx.1) hx.2, le_abs_self (log u), abs_nonneg (log l)]⟩

private theorem bound_secondD {l u x t : ℝ} (hl : 0 < l) (hl' : l ≤ 1)
    (hu : 1 ≤ u) (ht : 0 < t) (hx : x ∈ Icc l u) :
    ‖secondD x t‖ ≤ ‖firstD l t‖ * (|log l| + |log u| + (1+u)) := by
  have hp := hl.trans_le hx.1
  rw [secondD, norm_mul]
  refine mul_le_mul (mono_firstD hl hx.1 ht) ?_ (norm_nonneg _) (norm_nonneg _)
  split
  · refine (norm_add_le _ _).trans (add_le_add (ratio_log_bound hl hx) ?_)
    have he : log x - log (ratio x t) = log (1+t) - log (1+t/x) := by
      rw [ratio, log_div (by positivity) (by positivity),
        show 1+t/x = (x+t)/x by field_simp, log_div (by positivity) hp.ne']
      ring
    have b {y : ℝ} (hy : 0 < y) : ‖log (1+y)‖ ≤ y := by
      rw [norm_of_nonneg (log_nonneg (le_add_of_nonneg_right hy.le))]
      simpa using log_le_sub_one_of_pos (add_pos zero_lt_one hy)
    rw [he, norm_mul, norm_of_nonneg (div_pos hp ht).le]
    refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (b ht) (b (div_pos ht hp)))) (div_pos hp ht).le).trans ?_
    rw [show x/t * (t+t/x) = 1+x by field_simp; ring]
    exact add_le_add_left hx.2 _
  · have hm : ratio x t ∈ Icc l u := by
      rw [ratio]
      exact ⟨(le_div_iff₀ (by positivity)).mpr (by nlinarith [hx.1]),
        (div_le_iff₀ (by positivity)).mpr (by nlinarith [hx.2])⟩
    exact (ratio_log_bound hl hm).trans (le_add_of_nonneg_right (by linarith))

theorem cut_square_der {a : ℝ} (ha : 0 < a) :
    IntegrableOn (cut qlog a) (Ioi 0) ∧ IntegrableOn (secondD a) (Ioi 0) ∧
    HasDerivAt (fun x => ∫ t in Ioi (0 : ℝ), cut qlog x t)
      (∫ t in Ioi (0 : ℝ), secondD a t) a := by
  have hm : Measurable (secondD a) := by
    unfold secondD
    refine (fd_meas a).mul (Measurable.ite measurableSet_Iio ?_ ?_)
    all_goals unfold ratio; fun_prop
  exact uniform_integral ha (cut qlog) secondD (cut_meas (by unfold qlog; fun_prop)) hm
    (fun t ht => by simp [cut, qlog, ratio, (add_pos zero_lt_one ht).ne'])
    (fun _ ht _ hy => (cut_der hy ht).2)
    (fun l u hl hl' hu => ⟨_, (firstD_integral hl).1.integrable.norm.mul_const
      (|log l| + |log u| + (1+u)), fun _ ht _ hx => bound_secondD hl hl' hu ht hx⟩)

end
end LadderBox.Double
