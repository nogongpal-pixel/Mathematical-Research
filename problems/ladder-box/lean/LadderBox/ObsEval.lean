import LadderBox.Diagonal
import LadderBox.ObsSquare
import LadderBox.JBounds
import LadderBox.LogMoment

/-! # The square and diagonal identities in the cubic boundary table -/
noncomputable section
namespace LadderBox.Obs
open Real MeasureTheory Set
open LadderBox.Ratio

/-- The centered second moment eliminates K in favor of B, I and T. -/
theorem K_eq {x : ℝ} (hx : 0 < x) :
    K x = log x * Scalar.I x - Scalar.T x - 2 * B x := by
  refine eq_sub_of_add_eq ((square_from_moments hx (integralK hx) (integralB hx)
    (fun t ht hn => square_pair ht ?_)).trans (log_f_integral hx).2)
  have hi := density_square ht hn
  have hm : Measurable (fun v => centered v ^ 2) := by unfold centered; fun_prop
  have he := convolution ht hn hm hi.1
  exact ⟨he.1, he.2.trans hi.2⟩

private def incr (x t v : ℝ) : ℝ :=
  ∫ w, ∫ u, termJ x (x*t) ((w,v),u) ∂ray ∂ray

private theorem incr_value {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    Integrable (incr x t) ray ∧ (∫ v, incr x t v ∂ray) = obsJ x (x*t) := by
  have hi : Integrable (termJ x (x*t)) triples := tripleJ hx (mul_pos hx ht)
  have h := hi.integral_prod_left
  refine ⟨h.integral_prod_right, ?_⟩
  exact (integral_prod_symm _ h).symm

private theorem incr_meas (x : ℝ) : Measurable (fun p : ℝ × ℝ => incr x p.1 p.2) := by
  have hm : Measurable (fun p : ((ℝ × ℝ) × ℝ) × ℝ =>
      termJ x (x*p.1.1.1) ((p.1.2, p.1.1.2),p.2)) := by
    unfold termJ weight
    fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := ray)).integral_prod_right'
    (ν := ray) |>.measurable

private theorem incr_nonneg {x t v : ℝ} (hx : 0 < x) (ht : 0 < t) (hv : 0 < v) :
    0 ≤ incr x t v := by
  refine integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioi).mono fun w hw =>
    integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_))
  have hw' : 0 < w := hw
  have hu' : 0 < u := hu
  simp only [termJ, weight]
  exact mul_nonneg (by positivity) (log_nonneg (le_add_of_nonneg_right (by positivity)))

private theorem incr_int {x : ℝ} (hx : 0 < x) :
    Integrable (fun p : ℝ × ℝ => incr x p.1 p.2 / p.1) (unit.prod ray) := by
  have hm := (incr_meas x).div measurable_fst
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ?_
  refine ⟨(ae_restrict_mem measurableSet_Ioo).mono fun t ht =>
    (incr_value hx ht.1).1.div_const t, ?_⟩
  have hj : Integrable (fun p : ℝ × (ℝ × ℝ) × ℝ =>
      termJ x (x*p.1) p.2 / p.1) (unit.prod triples) := integrableJ hx hx
  refine hj.integral_prod_left.congr ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_)
  simp only [integral_div, ← obsJ_eq hx (mul_pos hx ht.1), ← (incr_value hx ht.1).2]
  rw [← integral_div]
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun v hv =>
    (norm_of_nonneg (div_nonneg (incr_nonneg hx ht.1 hv) ht.1.le)).symm)


private theorem incr_pointwise {x v : ℝ} (hx : 0 < x) (hv : 0 < v) :
    (∫ w, weight (w,v) * (centered w * ell x (w,v)) ∂ray) =
      ∫ t, incr x t v / t ∂unit := by
  have ha := affine_score zero_lt_one (div_pos hx hv)
  calc
    _ = exp (-v) * ∫ w, exp (-w) * (centered w * log (1+x/v*w)) ∂ray := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      simp only [weight, ell, div_mul_eq_mul_div]
      ring
    _ = _ := by
      rw [ha, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp only [incr, ← mul_div_assoc, ← integral_const_mul]
      refine congrArg (· / t) (integral_congr_ae
        ((ae_restrict_mem measurableSet_Ioi).mono fun w hw =>
          integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)))
      have hw' : 0 < w := hw
      have he : x/v*t*u/(1+x/v*w) = x*t*u/(v+x*w) := by field_simp
      simp only [termJ, weight, he]
      ring


theorem obsA_diagonal {x : ℝ} (hx : 0 < x) :
    obsA x = ∫ t, obsJ x (x*t) / t ∂unit := by
  have ht := integral_integral_swap (f := fun t v => incr x t v / t) (incr_int hx)
  rw [obsA, rays, integral_prod_symm _ (fixedA hx)]
  refine Eq.trans (integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono
    fun v hv => incr_pointwise hx hv)) (ht.symm.trans ?_)
  refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_)
  simp only [integral_div, (incr_value hx ht.1).2]

/-- Applying the gamma score to the numerator gives the diagonal
two-gap average, with all changes in the order of integration justified. -/
theorem A_eq_J {x : ℝ} (hx : 0 < x) : A x = J x x := by
  refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => ?_)
  simp only [obsA_diagonal (mul_pos hx hs.1), div_mul_eq_div_div_swap, integral_div]

end LadderBox.Obs
end
