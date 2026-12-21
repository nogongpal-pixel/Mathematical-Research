import LadderBox.FoldQuadrant

/-! # Absolute integrability and the coupled average of the three interactions -/
namespace LadderBox.Double
noncomputable section
open MeasureTheory Real Set
local notation "U" => Ioo (0 : ℝ) 1
variable {a s t x : ℝ}

theorem squareMean_measurable {f : ℝ → ℝ → ℝ → ℝ}
    (hm : Measurable (fun v : (ℝ × ℝ) × ℝ => f v.1.1 v.1.2 v.2)) :
    Measurable (fun a => squareMean (f a)) := by
  have h := StronglyMeasurable.integral_prod_right'
    (ν := unitIntervalMeasure) hm.stronglyMeasurable
  exact (StronglyMeasurable.integral_prod_right' (ν := unitIntervalMeasure) h).measurable

theorem measurable_meanThree : Measurable (fun a => squareMean (rowThree a)) :=
  squareMean_measurable (by unfold rowThree; fun_prop)

theorem measurable_meanFive : Measurable (fun a => squareMean (rowFive a)) :=
  squareMean_measurable (by unfold rowFive; fun_prop)

theorem measurable_meanTen : Measurable (fun a => squareMean (rowTen a)) :=
  squareMean_measurable (by unfold rowTen; fun_prop)

private theorem five_control (ha : 0 < a) :
    IntegrableOn (fun s => 1 + a / (1+a*s)) U ∧
    (∫ s in U, 1 + a / (1+a*s)) = 1 + log (1+a) := by
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < 1 + a * s :=
    fun s hs => add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ha.le hs.1)
  have hc : ContinuousOn (fun s => 1 + a / (1+a*s)) (Icc (0 : ℝ) 1) :=
    continuousOn_const.add (continuousOn_const.div
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        (fun s hs => (hpos s hs).ne'))
  have hd : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t => t + log (1+a*t)) (1 + a / (1+a*s)) s := by
    intro s hs
    simpa only [mul_one] using (hasDerivAt_id' s).add
      ((((hasDerivAt_id' s).const_mul a).const_add 1).log (hpos s hs).ne')
  have hi : IntervalIntegrable (fun s => 1 + a / (1+a*s)) volume 0 1 := hc.intervalIntegrable_of_Icc zero_le_one
  refine ⟨(hc.integrableOn_Icc).mono_set Ioo_subset_Icc_self, ?_⟩
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht)) hi
  simpa [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] using h

theorem meanFive_bound (ha : 0 < a) :
    |squareMean (rowFive a)| ≤ 1 + log (1+a) := by
  rw [← (five_control ha).2, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (five_control ha).1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hh := norm_setIntegral_le_of_norm_le_const (f := rowFive a s)
    (show volume U < ⊤ by simp) (fun t ht =>
      (Real.norm_eq_abs _).le.trans (rowFive_bound ha hs.1 ht.1))
  have sp := hs.1
  simp only [Real.volume_real_Ioo_of_le zero_le_one, sub_zero, mul_one] at hh
  refine hh.trans ?_
  rw [one_add_div (by positivity : 1+a*s ≠ 0)]
  exact div_le_div_of_nonneg_right (abs_le.mpr (by constructor <;> nlinarith)) (by positivity)

private theorem mean_nonneg {f : ℝ → ℝ → ℝ}
    (hf : ∀ s t : ℝ, 0 < s → 0 < t → 0 ≤ f s t) : 0 ≤ squareMean f :=
  setIntegral_nonneg measurableSet_Ioo fun _ hs =>
    setIntegral_nonneg measurableSet_Ioo fun _ ht => hf _ _ hs.1 ht.1

private theorem mean_nonpos {f : ℝ → ℝ → ℝ}
    (hf : ∀ s t : ℝ, 0 < s → 0 < t → f s t ≤ 0) : squareMean f ≤ 0 :=
  setIntegral_nonpos measurableSet_Ioo fun _ hs =>
    setIntegral_nonpos measurableSet_Ioo fun _ ht => hf _ _ hs.1 ht.1

private theorem numerThree (ha : 0 < a) (s t : ℝ) :
    1 + (s+t+s*t)/a - (1+s/a)*(1+t/a) = (a-1)/a^2 * (s*t) := by
  field_simp
  ring

private theorem numerTen (a s t : ℝ) :
    1 + s + t + a*s*t - (1+s)*(1+t) = (a-1) * (s*t) := by ring

theorem meanThreeTen_abs (ha : 0 < a) :
    |squareMean (rowThree a)| + |squareMean (rowTen a)| =
    |squareMean (rowThree a) + squareMean (rowTen a)| := by
  rcases le_total 1 a with hl | hl
  · have h3 : 0 ≤ squareMean (rowThree a) := by
      refine mean_nonneg fun s t hs ht => div_nonneg (log_nonneg
        ((one_le_div (by positivity)).mpr (sub_nonneg.mp ?_))) (by positivity)
      rw [numerThree ha s t]
      exact mul_nonneg (div_nonneg (sub_nonneg.mpr hl) (sq_nonneg _)) (mul_pos hs ht).le
    have h10 : 0 ≤ squareMean (rowTen a) := by
      refine mean_nonneg fun s t hs ht => div_nonneg (log_nonneg
        ((one_le_div (by positivity)).mpr (sub_nonneg.mp ?_))) (by positivity)
      rw [numerTen]
      exact mul_nonneg (sub_nonneg.mpr hl) (mul_pos hs ht).le
    rw [abs_of_nonneg h3, abs_of_nonneg h10, abs_of_nonneg (add_nonneg h3 h10)]
  · have h3 : squareMean (rowThree a) ≤ 0 := by
      refine mean_nonpos fun s t hs ht => div_nonpos_of_nonpos_of_nonneg
        (log_nonpos (by positivity) ((div_le_one (by positivity)).mpr
          (sub_nonpos.mp ?_))) (by positivity)
      rw [numerThree ha s t]
      exact mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) (sq_nonneg _)) (mul_pos hs ht).le
    have h10 : squareMean (rowTen a) ≤ 0 := by
      refine mean_nonpos fun s t hs ht => div_nonpos_of_nonpos_of_nonneg
        (log_nonpos (by positivity) ((div_le_one (by positivity)).mpr
          (sub_nonpos.mp ?_))) (by positivity)
      rw [numerTen]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) (mul_pos hs ht).le
    rw [abs_of_nonpos h3, abs_of_nonpos h10, abs_of_nonpos (add_nonpos h3 h10), neg_add]

private theorem meanFive_control (hx : 0 < x) {r : ℝ} (hr : 0 < r) :
    |squareMean (rowFive (r/x))| ≤ 1 + log (1+1/x) + |log r| := by
  refine (meanFive_bound (div_pos hr hx)).trans ?_
  rcases le_total r 1 with h | h
  · exact le_add_of_le_of_nonneg (add_le_add_left (log_le_log
      (by positivity) (add_le_add_left (div_le_div_of_nonneg_right h hx.le) _)) _) (abs_nonneg _)
  · have hl : 1+r/x ≤ (1+1/x)*r := by
      rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]
      exact add_le_add_right h _
    have he := log_le_log (by positivity : 0 < 1+r/x) hl
    rw [log_mul (by positivity) hr.ne'] at he
    linarith [le_abs_self (log r)]

theorem rowFive_average_integrable (hx : 0 < x) :
    IntegrableOn (fun r => p r * squareMean (rowFive (r/x))) (Ioi 0) := by
  have h := (p_int.1.integrable.mul_const (1+log (1+1/x))).add
    (logWeight_fold 1).1.integrable.abs
  refine h.mono' (Measurable.aestronglyMeasurable ((show Measurable p by unfold p; fun_prop).mul
    (measurable_meanFive.comp (measurable_id.div measurable_const)))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hp : 0 ≤ p r := inv_nonneg.mpr (sq_nonneg _)
  simp only [Real.norm_eq_abs, Pi.add_apply, logWeight, pow_one, abs_mul, abs_of_nonneg hp]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (meanFive_control hx hr) hp

private theorem meanThreeTen_control (ha : 0 < a) :
    |squareMean (rowThree a)| + |squareMean (rowTen a)| ≤
      |G a| + 2*|squareMean (rowFive a)| := by
  rw [meanThreeTen_abs ha, show squareMean (rowThree a) + squareMean (rowTen a) =
    G a - 2*squareMean (rowFive a) by rw [G_rows ha]; ring]
  simpa only [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] using
    abs_sub (G a) (2*squareMean (rowFive a))

private theorem row_average_integrable (hx : 0 < x) (f : ℝ → ℝ → ℝ → ℝ)
    (hm : Measurable (fun a => squareMean (f a)))
    (hb : ∀ a, 0 < a → |squareMean (f a)| ≤ |squareMean (rowThree a)| +
      |squareMean (rowTen a)|) :
    IntegrableOn (fun r => p r * squareMean (f (r/x))) (Ioi 0) := by
  have h := (average_G hx).1.integrable.abs.add
    ((rowFive_average_integrable hx).integrable.abs.const_mul 2)
  refine h.mono' (Measurable.aestronglyMeasurable ((show Measurable p by unfold p; fun_prop).mul
    (hm.comp (measurable_id.div measurable_const)))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hp : 0 ≤ p r := inv_nonneg.mpr (sq_nonneg _)
  simp only [Real.norm_eq_abs, Pi.add_apply, abs_mul, abs_of_nonneg hp]
  have hq : 0 < r/x := div_pos hr hx
  rw [mul_left_comm (2:ℝ), ← mul_add]
  exact mul_le_mul_of_nonneg_left ((hb _ hq).trans (meanThreeTen_control hq)) hp

theorem rowThree_average_integrable (hx : 0 < x) :
    IntegrableOn (fun r => p r * squareMean (rowThree (r/x))) (Ioi 0) :=
  row_average_integrable hx rowThree measurable_meanThree
    (fun _ _ => le_add_of_nonneg_right (abs_nonneg _))

theorem rowTen_average_integrable (hx : 0 < x) :
    IntegrableOn (fun r => p r * squareMean (rowTen (r/x))) (Ioi 0) :=
  row_average_integrable hx rowTen measurable_meanTen
    (fun _ _ => le_add_of_nonneg_left (abs_nonneg _))

/-- The weighted combination F₃ + 2F₅ + F₁₀ from the two-gap table. -/
theorem average_rows (hx : 0 < x) :
    (∫ r in Ioi (0 : ℝ), p r * squareMean (rowThree (r/x))) +
    2 * (∫ r in Ioi (0 : ℝ), p r * squareMean (rowFive (r/x))) +
    (∫ r in Ioi (0 : ℝ), p r * squareMean (rowTen (r/x))) =
    2 * Sector.zetaNat 3 - (log x)^3/6 - H x := by
  have i3 := rowThree_average_integrable hx
  have i5 := (rowFive_average_integrable hx).integrable.const_mul 2
  have i10 := rowTen_average_integrable hx
  rw [← Scalar.T_one_zeta, scalar_T zero_lt_one, ← (average_G hx).2,
    ← integral_const_mul, ← integral_add i3 i5]
  erw [← integral_add (i3.integrable.add i5) i10]
  exact setIntegral_congr_fun measurableSet_Ioi (fun r hr => by
    rw [G_rows (div_pos (show 0 < r from hr) hx), Pi.add_apply]
    ring)

end
end LadderBox.Double
