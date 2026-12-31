module

public import MirrorPeriods.SunsetExtra.ReflectionJacobian

/-!
# Stieltjes representation of the logarithm from the exact tail
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter Set Real
open scoped Topology

def reflectionStep (z : ℂ) : ℂ := (1-z)/z

def layerWeight (w u : ℝ) : ℝ := (u+w)⁻¹

def layerSlice {n : ℕ} (w u : ℝ) (x : Angles n) : ℝ :=
  if 1-u < scaled x then layerWeight w u else 0

variable {n : ℕ} {z w u : ℝ}

theorem layerWeight_integral (hw : 0 < w) {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    (∫ u in Ioo a b, layerWeight w u) = log ((b+w)/(a+w)) := by
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hb]
  unfold layerWeight
  rw [intervalIntegral.integral_comp_add_right (fun x : ℝ => x⁻¹)]
  apply integral_inv
  rw [uIcc_of_le (add_le_add_left hb w)]
  exact fun h => not_le.mpr (add_pos_of_nonneg_of_pos ha hw) h.1

theorem layerSlice_integral (hw : 0 < w) (x : Angles n) :
    (∫ u in Ioo (0:ℝ) 1, layerSlice w u x) =
      log ((1+w)/(1-scaled x+w)) := by
  have hx := sub_nonneg.mpr (scaled_le x)
  have hy := sub_le_self (1:ℝ) (scaled_nn x)
  rw [← layerWeight_integral hw hx hy]
  refine (cap_restrict measurableSet_Ioo measurableSet_Ioo
    (Ioo_subset_Ioo hx le_rfl) (f := fun u => layerSlice w u x) ?_).trans ?_
  · intro t ht h
    exact ite_eq_right (fun he => h ⟨by linarith,ht.2⟩)
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  exact ite_eq_left (show 1 - t < scaled x by linarith only [ht.1])

theorem layerSlice_integrable (n : ℕ) (hw : 0 < w) :
    Integrable (Function.uncurry (layerSlice (n := n) w))
      ((volume.restrict (Ioo (0:ℝ) 1)).prod (torus n)) := by
  apply (integrable_const (w⁻¹)).mono'
  · apply Measurable.aestronglyMeasurable
    unfold Function.uncurry layerSlice layerWeight
    apply Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const
  have h : ∀ᵐ p ∂(volume.restrict (Ioo (0:ℝ) 1)).prod (torus n), p.1 ∈ Ioo (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [h] with p hp
  have h0 := hp.1
  simp only [Function.uncurry, layerSlice,layerWeight]
  split
  · rw [Real.norm_of_nonneg (by positivity)]
    exact inv_anti₀ hw (le_add_of_nonneg_left h0.le)
  rw [norm_zero]; positivity

theorem layerSlice_torus (n : ℕ) (u w : ℝ) :
    (∫ x, layerSlice w u x ∂torus n) =
      reflectionTail n (1-u) * (u+w)⁻¹ := by
  rw [reflectionTail,← integral_mul_const]
  simp only [layerSlice,layerWeight,ite_mul,one_mul,zero_mul]

theorem layer_fubini (n : ℕ) (hw : 0 < w) :
    (∫ x, log ((1+w)/(1-scaled x+w)) ∂torus n) =
      ∫ u in Ioo (0:ℝ) 1, reflectionTail n (1-u) * (u+w)⁻¹ := by
  simpa only [layerSlice_integral hw,layerSlice_torus] using
    (integral_integral_swap (layerSlice_integrable n hw)).symm

theorem layer_log (hz : 0 < z) (hz' : z < 1) (x : Angles n) :
    -Complex.log (1 - (z:ℂ) * (scaled x:ℂ)) =
      ((log ((1 + (1-z)/z)/(1-scaled x+(1-z)/z)) : ℝ) : ℂ) := by
  have hw : 0 < (1-z)/z := div_pos (sub_pos.mpr hz') hz
  have hx := sub_nonneg.mpr (scaled_le x)
  have hx' := add_pos_of_nonneg_of_pos hx hw
  have h : 0 < 1 - z*scaled x := sub_pos.mpr
    ((mul_le_of_le_one_right hz.le (scaled_le x)).trans_lt hz')
  have he : (1 + (1-z)/z)/(1-scaled x+(1-z)/z) = (1-z*scaled x)⁻¹ := by
    field_simp
    ring
  rw [he,Real.log_inv,Complex.ofReal_neg,Complex.ofReal_log h.le,Complex.ofReal_sub,
    Complex.ofReal_mul,Complex.ofReal_one]

def reflectionTransform (n : ℕ) (w : ℂ) : ℂ :=
  ∫ u in Ioo (0:ℝ) 1, (reflectionTail n (1-u):ℂ) / ((u:ℂ)+w)

theorem reflectionStep_real (z : ℝ) :
    reflectionStep (z:ℂ) = (((1-z)/z:ℝ):ℂ) := by
  simp only [reflectionStep,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one]

theorem sourceLog_layer (hn : 4 ≤ n) (hz : 0 < z) (hz' : z < 1) :
    sourceLog n (z:ℂ) = reflectionTransform n (reflectionStep z) := by
  have hw := div_pos (sub_pos.mpr hz') hz
  rw [sourceLog_torus hn,torusLog]
  simp only [layer_log hz hz',integral_complex_ofReal]
  rw [layer_fubini n hw,← integral_complex_ofReal,reflectionTransform,reflectionStep_real]
  simp only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_add,div_eq_mul_inv]

variable {a : ℝ}

def reflectionHigh (n : ℕ) (a : ℝ) (w : ℂ) : ℂ :=
  ∫ u in Ioo a 1, (reflectionTail n (1-u):ℂ) / ((u:ℂ)+w)

theorem reflectionTail_norm (n : ℕ) (u : ℝ) : ‖(reflectionTail n (1-u):ℂ)‖ ≤ 1 := by
  rw [Complex.norm_of_nonneg (reflectionTail_nonneg _ _)]; exact reflectionTail_le _ _

theorem reflected_denominator {v : ℂ} (hu : a < u) (hv : v ∈ Metric.ball (0:ℂ) (a/2)) :
    a/2 < ‖(u:ℂ)+v‖ := by
  rw [Metric.mem_ball,dist_zero_right] at hv
  have h := norm_sub_le ((u:ℂ)+v) v
  rw [add_sub_cancel_right,Complex.norm_real,Real.norm_eq_abs] at h
  linarith only [h,hv,hu,le_abs_self u]

theorem reflectionHigh_analytic (n : ℕ) (ha : 0 < a) :
    AnalyticAt ℂ (reflectionHigh n a) 0 := by
  refine analytic_param_integral (F := fun w u => (reflectionTail n (1-u):ℂ) / ((u:ℂ)+w))
    (Metric.ball_mem_nhds _ (half_pos ha)) ?_ ?_
    (integrable_const ((a/2)⁻¹)) ?_
  · exact fun _ _ => Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu v hv
    have h := (half_pos ha).trans (reflected_denominator hu.1 hv)
    exact AnalyticAt.fun_div analyticAt_const (analyticAt_const.fun_add analyticAt_id)
      (norm_pos_iff.mp h)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu v hv
  rw [norm_div,div_eq_mul_inv]
  exact (mul_le_of_le_one_left (inv_nonneg.mpr (norm_nonneg _))
    (reflectionTail_norm n u)).trans (inv_anti₀ (half_pos ha) (reflected_denominator hu.1 hv).le)

theorem reflectionTransform_integrable (n : ℕ) (hw : 0 < w) :
    IntegrableOn (fun u : ℝ => (reflectionTail n (1-u):ℂ) / ((u:ℂ)+w)) (Ioc (0:ℝ) 1) := by
  apply (integrable_const (w⁻¹)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [norm_div,← Complex.ofReal_add,Complex.norm_of_nonneg (add_pos hu.1 hw).le,div_eq_mul_inv]
  exact (mul_le_of_le_one_left (inv_nonneg.mpr (add_pos hu.1 hw).le)
    (reflectionTail_norm n u)).trans (inv_anti₀ hw (le_add_of_nonneg_left hu.1.le))

theorem reflectionTransform_split (n : ℕ) (hw : 0 < w) (ha : 0 < a) (ha' : a < 1) :
    reflectionTransform n (w:ℂ) =
      (∫ u in Ioo (0:ℝ) a, (reflectionTail n (1-u):ℂ) / ((u:ℂ)+w)) +
      reflectionHigh n a w := by
  have hi := reflectionTransform_integrable n hw
  unfold reflectionTransform reflectionHigh
  rw [← integral_Ioc_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo,← Ioc_union_Ioc_eq_Ioc ha.le ha'.le]
  apply setIntegral_union _ measurableSet_Ioc (hi.mono_set (Ioc_subset_Ioc_right ha'.le))
    (hi.mono_set (Ioc_subset_Ioc_left ha.le))
  exact disjoint_left.mpr fun _ hx hy => not_lt.mpr hx.2 hy.1

end MirrorPeriods.Sunset
