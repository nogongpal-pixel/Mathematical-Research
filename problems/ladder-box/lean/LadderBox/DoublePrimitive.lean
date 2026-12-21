import LadderBox.DoubleBoundary
import LadderBox.Scalar

/-! Identification of the logarithmic primitive using the inversion law in Section 4. -/
namespace LadderBox.Double
noncomputable section
open MeasureTheory Real Set Filter Topology

theorem scalar_I {x : ℝ} (hx : 0 < x) : Scalar.I x = I x := by
  have hn : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by simp [ae_iff]
  rw [Scalar.I, intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo, I]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hn] with t ht hne
  rw [Scalar.f_eq ht.1, if_neg hne, d, div_right_comm, mul_div_cancel_left₀ _ ht.1.ne']

theorem scalar_T {x : ℝ} (hx : 0 < x) : Scalar.T x = T x := by
  rw [Scalar.T, intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo, T]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht => by rw [scalar_I ht.1]

theorem T_der {x : ℝ} (hx : 0 < x) : HasDerivAt T (I x / x) x := by
  rw [← scalar_I hx]
  exact (Scalar.deriv_T hx).congr_of_eventuallyEq ((eventually_gt_nhds hx).mono
    fun _ ht => (scalar_T ht).symm)

theorem I_inversion {x : ℝ} (hx : 0 < x) :
    I x + I x⁻¹ = 2*zetaTwo + (log x)^2/2 := by
  simpa only [scalar_I hx, scalar_I (inv_pos.mpr hx), scalar_I zero_lt_one, show I 1 = zetaTwo
    from rfl] using Scalar.I_inversion hx

/-- Logarithmic derivative for the fixed-ratio closed form.
The combination `zetaTwo - I y` is the real dilogarithm at `1-y`. -/
theorem closedG_der (c : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (closedG c) (((log y)^2 + zetaTwo - I y)/y) y := by
  have hl := hasDerivAt_log hy.ne'
  have hi := (T_der (inv_pos.mpr hy)).comp y (hasDerivAt_inv hy.ne')
  have hd := (((((hl.pow 3).div_const 6).sub (hl.const_mul zetaTwo)).add_const (2*c)).sub hi)
  unfold closedG
  simp only [one_div, Function.comp_def] at hd ⊢
  convert hd using 1
  rw [show I y⁻¹ = 2*zetaTwo + (log y)^2/2 - I y by linarith [I_inversion hy]]
  field_simp
  ring

/-- For any primitive arising from the subtracted quadrant integrals, the
normalization at one and derivative alone suffice to fix its value. -/
theorem primitive_unique {G : ℝ → ℝ} (h₁ : G 1 = 0)
    (hG : ∀ y : ℝ, 0 < y → HasDerivAt G (((log y)^2 + zetaTwo - I y)/y) y)
    {y : ℝ} (hy : 0 < y) : G y = closedG (T 1 / 2) y := by
  have h (t : ℝ) (ht : 0 < t) : HasDerivAt (fun u => G u - closedG (T 1 / 2) u) 0 t := by
    simpa only [sub_self] using (hG t ht).sub (closedG_der (T 1 / 2) ht)
  have he : G y - closedG (T 1 / 2) y = G 1 - closedG (T 1 / 2) 1 :=
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun t ht => (h t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (h t ht).deriv) hy (show (0 : ℝ) < 1 from zero_lt_one)
  have hzero : closedG (T 1 / 2) 1 = 0 := by simp [closedG]; ring
  exact sub_eq_zero.mp (by simpa [h₁, hzero] using he)

/-- This final reduction states explicitly which derivative of the quadrant
integral is still needed to deduce the averaged boundary formula. -/
theorem average_of_derivative {G : ℝ → ℝ} (h₁ : G 1 = 0)
    (hG : ∀ y : ℝ, 0 < y → HasDerivAt G (((log y)^2 + zetaTwo - I y)/y) y)
    {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun r => p r * G (r/x)) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), p r * G (r/x)) = T 1 - (log x)^3/6 - H x := by
  have he : EqOn (fun r => p r * G (r/x)) (fun r => p r * closedG (T 1 / 2) (r/x)) (Ioi 0) :=
    fun r hr => congrArg (p r * ·) (primitive_unique h₁ hG (div_pos hr hx))
  rw [integrableOn_congr_fun he measurableSet_Ioi, setIntegral_congr_fun measurableSet_Ioi he,
    (average_closedG (T 1 / 2) hx).2]
  exact ⟨(average_closedG (T 1 / 2) hx).1, by ring⟩

theorem dilog_value {x : ℝ} (hx : 0 < x) :
    Scalar.Li₂ (1-x) = zetaTwo - I x := by
  have he := Scalar.I_eq hx
  rw [scalar_I hx, ← Scalar.I_one_eq, scalar_I zero_lt_one] at he
  change Scalar.Li₂ (1-x) = I 1 - I x
  linarith

/-- The actual averaged dilogarithm including absolute convergence,
with the density of `R` in the original, non-inverted coordinate. -/
theorem average_Li₂ {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun r => p r * Scalar.Li₂ (1-z*r)) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), p r * Scalar.Li₂ (1-z*r)) =
      zetaTwo - z/(1+z) * (3*zetaTwo + (log z)^2/2) := by
  have he : EqOn (fun r => p r * Scalar.Li₂ (1-z*r))
      (fun r => p r * (zetaTwo - I (z*r))) (Ioi 0) :=
    fun r hr => congrArg (p r * ·) (dilog_value (mul_pos hz hr))
  refine ⟨?_, (setIntegral_congr_fun measurableSet_Ioi he).trans (average_dilog hz)⟩
  have img : (fun t : ℝ => t⁻¹) '' Ioi 0 = Ioi 0 :=
    Subset.antisymm (Set.image_subset_iff.mpr (fun t ht => show 0 < t⁻¹ from inv_pos.mpr ht))
      (fun t ht => ⟨t⁻¹, show 0 < t⁻¹ from inv_pos.mpr ht, inv_inv t⟩)
  have der : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t => t⁻¹) (-(t^2)⁻¹) (Ioi 0) t :=
    fun t ht => (hasDerivAt_inv (ne_of_gt ht)).hasDerivWithinAt
  have inj : InjOn (fun t : ℝ => t⁻¹) (Ioi 0) := inv_injective.injOn
  have hi : IntegrableOn (fun r => p r * zetaTwo - p r * I (z/r)) (Ioi 0) :=
    (p_int.1.integrable.mul_const _).sub (average_I hz).1
  rw [integrableOn_congr_fun he measurableSet_Ioi,
    ← img, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi der inj]
  refine hi.congr_fun (fun r hr => ?_) measurableSet_Ioi
  have hr' : 0 < r := hr
  simp only [p, smul_eq_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg r)),
    ← div_eq_mul_inv z]
  field_simp
  ring

theorem closedG_der_dilog (c : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (closedG c) (((log y)^2 + Scalar.Li₂ (1-y))/y) y := by
  rw [dilog_value hy, ← add_sub_assoc]
  exact closedG_der c hy

end
end LadderBox.Double
