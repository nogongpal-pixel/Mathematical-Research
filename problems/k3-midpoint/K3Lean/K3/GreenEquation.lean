import K3.BoundaryTerm
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Mixed Laplacian of the regularized Green function

The second derivative admits a locally uniform, integrable majorant. The mean
value theorem supplies a majorant for the first derivative and the difference
from the value at zero. We may therefore differentiate the Fourier integral
twice. The mode equations then give the mixed Laplacian.
-/

open Filter MeasureTheory Real Set
open scoped Topology

noncomputable section
namespace K3.Green
open Modes

variable {h ξ : ℝ}

private def dd (h ξ : ℝ) (j : ℕ) (v : ℝ) :=
  (-(ξ^2) * amp h ξ j * cos (v * ξ) + 2 * cutoff ξ) / ξ^3

private theorem dderiv (h ξ : ℝ) (j : ℕ) (v : ℝ) :
    HasDerivAt (dMode h ξ j) (dd h ξ j v) v :=
  let m := ((hasDerivAt_id' v).mul_const ξ).congr_deriv (one_mul ξ)
  let g := ((m.sin.fun_neg).mul_const ξ).const_mul (amp h ξ j)
  let p := ((hasDerivAt_id' v).const_mul 2).mul_const (cutoff ξ)
  ((g.fun_add p).div_const (ξ^3)).congr_deriv (by unfold dd; ring)

private theorem rge (h ξ : ℝ) : 1 ≤ radius h ξ :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))

private theorem ap (h ξ : ℝ) (j : ℕ) : 0 < amp h ξ j := by
  unfold amp radius
  positivity

private theorem a0 (hh : 0 < h) (hx : 0 < ξ) (j : ℕ) :
    amp h ξ j ≤ 1 / radius h ξ :=
  let hl : 0 ≤ lam h ξ :=
    mul_nonneg zero_le_two (Real.arsinh_nonneg_iff.mpr (by positivity))
  let hr := zero_lt_one.trans_le (rge h ξ)
  mul_le_of_le_one_right (by positivity : 0 ≤ 1 / radius h ξ)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by simp) hl))

private theorem a1 (hh : 0 < h) (hx : 0 < ξ) (j : ℕ) :
    amp h ξ j ≤ 1 :=
  (a0 hh hx j).trans (one_div_le_one_div_of_le zero_lt_one (rge h ξ) |>.trans_eq (div_one _))

private theorem adiff (h ξ : ℝ) (j : ℕ) :
    amp h ξ j - amp h ξ (j+1) ≤ h*ξ := by
  induction j with
  | zero =>
    rw [zero_add, amp_one]
    linarith only [mul_nonneg (ap h ξ 0).le (show 0 ≤ h^2*ξ^2 by positivity)]
  | succ j ih =>
    rw [show j + 1 + 1 = j + 2 from rfl, amp_two]
    linarith only [ih, mul_nonneg (ap h ξ (j+1)).le (show 0 ≤ h^2*ξ^2 by positivity)]

private theorem radius_le (hh : 0 < h) (hx : 0 < ξ) :
    radius h ξ ≤ 1 + h*ξ := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  linarith only [mul_pos hh hx, sq_nonneg (h*ξ)]

private theorem amp_loss_zero (hh : 0 < h) (hx : 0 < ξ) :
    1 - amp h ξ 0 ≤ h * ξ := by
  have hr := zero_lt_one.trans_le (rge h ξ)
  rw [amp_zero, sub_le_comm, le_div_iff₀ hr]
  linarith only [radius_le hh hx, mul_le_mul_of_nonneg_left (rge h ξ) (mul_pos hh hx).le]

private theorem amp_loss (hh : 0 < h) (hx : 0 < ξ) (j : ℕ) :
    1 - amp h ξ j ≤ (j+1:ℝ) * h * ξ := by
  induction j with
  | zero => simpa using amp_loss_zero hh hx
  | succ j ih =>
    rw [Nat.cast_succ]
    linarith only [ih, adiff h ξ j]

private theorem low_dd (hh : 0 < h) (hx : 0 < ξ) (hlt : ξ < 1)
    (j : ℕ) {R v : ℝ} (hv : |v| ≤ R) :
    ‖dd h ξ j v‖ ≤ (j+1:ℝ) * h + R := by
  have eq : dd h ξ j v = (1 - amp h ξ j * cos (v*ξ))/ξ := by
    rw [dd, cutoff, ite_eq_left hlt]
    field_simp
    ring
  have cp := (mul_le_of_le_one_right (ap h ξ j).le (cos_le_one (v*ξ))).trans (a1 hh hx j)
  rw [eq, Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr cp) hx.le), div_le_iff₀ hx]
  have cw : 1 - cos (v*ξ) ≤ |v| * ξ := by
    simpa [abs_of_pos hx] using (abs_le.mp (abs_cos_sub_cos_le 0 (v*ξ))).2
  linarith only [amp_loss hh hx j, cw, mul_le_mul_of_nonneg_right hv hx.le,
    mul_le_of_le_one_left (sub_nonneg.mpr (cos_le_one (v*ξ))) (a1 hh hx j)]

private theorem high_dd (hh : 0 < h) (hx : 0 < ξ) (hlt : ¬ξ < 1) (j : ℕ) (v : ℝ) :
    ‖dd h ξ j v‖ ≤ (2 / h) / ξ^2 := by
  have eq : dd h ξ j v = -(amp h ξ j * cos (v*ξ)) / ξ := by
    rw [dd, cutoff, ite_eq_right hlt]
    field_simp
    simp
  rw [eq, Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_of_pos (ap h ξ j), abs_of_pos hx]
  refine (div_le_div_of_nonneg_right
    ((mul_le_of_le_one_right (ap h ξ j).le (abs_cos_le_one _)).trans (a0 hh hx j)) hx.le).trans ?_
  have hr := zero_lt_one.trans_le (rge h ξ)
  field_simp
  rw [← div_le_iff₀ zero_lt_two, radius, le_sqrt (by positivity) (by positivity)]
  linarith only

private def major (h : ℝ) (j : ℕ) (R ξ : ℝ) :=
  if ξ < 1 then (j+1:ℝ)*h + R else (2/h)/ξ^2

private theorem dd_bound (hh : 0 < h) (hx : 0 < ξ) (j : ℕ) {R v : ℝ} (hv : |v| ≤ R) :
    ‖dd h ξ j v‖ ≤ major h j R ξ := by
  unfold major
  split
  · exact low_dd hh hx ‹ξ < 1› j hv
  · exact high_dd hh hx ‹¬ξ < 1› j v

private theorem major_int (h : ℝ) (j : ℕ) (R : ℝ) :
    IntegrableOn (major h j R) (Ioi 0) := by
  rw [← Ioo_union_Ici_eq_Ioi (zero_lt_one : (0:ℝ) < 1)]
  refine IntegrableOn.union
    ((integrableOn_const (C := (j+1:ℝ)*h + R) (by simp [Real.volume_Ioo])).congr_fun
      (fun x hx => (ite_eq_left hx.2).symm) measurableSet_Ioo) ?_
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  refine IntegrableOn.congr_fun
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) zero_lt_one).const_mul (2/h))
    (fun x hx => ?_) measurableSet_Ioi
  rw [Real.rpow_neg (zero_lt_one.trans (mem_Ioi.mp hx)).le, Real.rpow_two, major,
    ite_eq_right (mem_Ioi.mp hx).not_gt, ← div_eq_mul_inv]

private theorem jump_bound {F F' : ℝ → ℝ} {C R v : ℝ}
    (h : ∀ t, HasDerivAt F (F' t) t)
    (b : ∀ t, |t| ≤ R → ‖F' t‖ ≤ C) (hv : |v| ≤ R) :
    ‖F v - F 0‖ ≤ C * |v| := by
  have hr := (abs_nonneg v).trans hv
  simpa only [sub_zero, Real.norm_eq_abs] using
    (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := F') (fun t _ => (h t).hasDerivWithinAt)
      (fun t ht => b t (abs_le.mpr ht)) ⟨neg_nonpos.mpr hr, hr⟩ (abs_le.mp hv)

private theorem d_bound (hh : 0 < h) (hx : 0 < ξ) (j : ℕ) {R v : ℝ} (hv : |v| ≤ R) :
    ‖dMode h ξ j v‖ ≤ major h j R ξ * R := by
  have he := jump_bound (dderiv h ξ j) (fun _ ht => dd_bound hh hx j ht) hv
  simpa only [show dMode h ξ j 0 = 0 by simp [dMode], sub_zero] using
    he.trans (mul_le_mul_of_nonneg_left hv ((norm_nonneg _).trans (dd_bound hh hx j hv)))

private theorem am (h : ℝ) (j : ℕ) : Measurable (fun ξ => amp h ξ j) := by
  have h₀ : Measurable Real.arsinh := continuous_arsinh.measurable
  unfold amp radius lam
  fun_prop

private theorem cm : Measurable cutoff :=
  Measurable.ite measurableSet_Iio (by fun_prop) measurable_const

private theorem mode_meas (h : ℝ) (j : ℕ) (v : ℝ) :
    Measurable (fun ξ => mode h ξ j v) := by
  have hm := am h j
  have hc := cm
  unfold mode
  fun_prop

private theorem d_meas (h : ℝ) (j : ℕ) (v : ℝ) :
    Measurable (fun ξ => dMode h ξ j v) := by
  have hm := am h j
  have hc := cm
  unfold dMode
  fun_prop

private theorem dd_meas (h : ℝ) (j : ℕ) (v : ℝ) :
    Measurable (fun ξ => dd h ξ j v) := by
  have hm := am h j
  have hc := cm
  unfold dd
  fun_prop

private theorem integral_derivative {F F' : ℝ → ℝ → ℝ} {M : ℝ → ℝ → ℝ}
    (meas : ∀ v, Measurable (F v)) (meas' : ∀ v, Measurable (F' v))
    (int : IntegrableOn (F 0) (Ioi 0)) (im : ∀ R, IntegrableOn (M R) (Ioi 0))
    (bound : ∀ ξ, 0 < ξ → ∀ R v, |v| ≤ R → ‖F' v ξ‖ ≤ M R ξ)
    (diff : ∀ ξ v, HasDerivAt (fun t => F t ξ) (F' v ξ) v)
    (v : ℝ) :
    IntegrableOn (F v) (Ioi 0) ∧ IntegrableOn (F' v) (Ioi 0) ∧
    HasDerivAt (fun t => ∫ ξ in Ioi 0, F t ξ) (∫ ξ in Ioi 0, F' v ξ) v := by
  have hi : IntegrableOn (F v) (Ioi 0) := by
    have hdiff : IntegrableOn (fun ξ => F v ξ - F 0 ξ) (Ioi 0) := by
      refine ((im |v|).mul_const |v|).mono'
        ((meas v).sub (meas 0)).aestronglyMeasurable ?_
      exact (ae_restrict_mem measurableSet_Ioi).mono fun ξ hx =>
        jump_bound (F' := fun t => F' t ξ) (diff ξ) (bound ξ hx |v|) le_rfl
    simpa only [Pi.add_def, sub_add_cancel] using hdiff.add int
  have hs : {t : ℝ | |t| < |v| + 1} ∈ 𝓝 v :=
    continuous_abs.continuousAt.preimage_mem_nhds (gt_mem_nhds (by linarith only))
  exact ⟨hi, hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') hs
    (Eventually.of_forall fun t => (meas t).aestronglyMeasurable) hi
    (meas' v).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun ξ hx t ht => bound ξ hx _ t
      (le_of_lt (show |t| < |v|+1 from ht))) (im (|v|+1))
    (Eventually.of_forall fun ξ t _ => diff ξ t)⟩

private theorem twice (hh : 0 < h) (j : ℕ) (v : ℝ) :
    IntegrableOn (fun ξ => dd h ξ j v) (Ioi 0) ∧
    HasDerivAt (fun t => ∫ ξ in Ioi 0, dMode h ξ j t) (∫ ξ in Ioi 0, dd h ξ j v) v :=
  (integral_derivative (F := fun t ξ => dMode h ξ j t) (F' := fun t ξ => dd h ξ j t)
    (d_meas h j) (dd_meas h j) (by simp [dMode]) (major_int h j)
    (fun _ hx _ _ hv => dd_bound hh hx j hv) (fun ξ => dderiv h ξ j) v).2

private theorem once (hh : 0 < h) (j : ℕ) (v : ℝ)
    (hi : IntegrableOn (fun ξ => mode h ξ j 0) (Ioi 0)) :
    IntegrableOn (fun ξ => mode h ξ j v) (Ioi 0) ∧
    IntegrableOn (fun ξ => dMode h ξ j v) (Ioi 0) ∧
    HasDerivAt (fun t => ∫ ξ in Ioi 0, mode h ξ j t) (∫ ξ in Ioi 0, dMode h ξ j v) v :=
  integral_derivative (F := fun t ξ => mode h ξ j t) (F' := fun t ξ => dMode h ξ j t)
    (M := fun R ξ => major h j R ξ * R) (mode_meas h j) (d_meas h j)
    hi (fun R => (major_int h j R).mul_const R)
    (fun _ hx _ _ hv => d_bound hh hx j hv) (fun ξ => derivative h ξ j) v

private def force (h v ξ : ℝ) := 2 * (1 - cos (v*ξ)) / (h*ξ^2)

private theorem first_eq (hh : 0 < h) (hx : 0 < ξ) (v : ℝ) :
    mode h ξ 1 v = mode h ξ 0 v + (force h v ξ - dd h ξ 0 v) * (h^2/2) := by
  have hb := ghost hh hx v
  rw [Modes.deriv2, ← dd, ← force] at hb
  rw [← hb, add_sub_cancel_left]
  field_simp
  ring

private theorem next_eq (hh : 0 < h) (hx : 0 < ξ) (j : ℕ) (v : ℝ) :
    mode h ξ (j+2) v =
      2 * mode h ξ (j+1) v - mode h ξ j v - dd h ξ (j+1) v * h^2 := by
  have hi := Modes.interior hh hx j v
  rw [Modes.deriv2, ← dd, add_eq_zero_iff_neg_eq, eq_div_iff (by positivity)] at hi
  linarith only [hi]

private theorem force_int (h v : ℝ) : IntegrableOn (force h v) (Ioi 0) :=
  BoundaryTerm.boundary_integrable h v

theorem mode_integrable (hh : 0 < h) (j : ℕ) (v : ℝ) :
    IntegrableOn (fun ξ => mode h ξ j v) (Ioi 0) := by
  have hz := (once hh 0 v (midpoint_integrable hh)).1
  induction j using Nat.twoStepInduction
  · exact hz
  · exact IntegrableOn.congr_fun
      (hz.add (((force_int h v).sub (twice hh 0 v).1).mul_const (h^2/2)))
      (fun _ hx => (first_eq hh hx v).symm) measurableSet_Ioi
  case more j hi hj =>
    exact IntegrableOn.congr_fun
      (((hj.const_mul 2).sub hi).sub ((twice hh (j+1) v).1.mul_const (h^2)))
      (fun _ hx => (next_eq hh hx j v).symm) measurableSet_Ioi

/-- The regularized Fourier integral (3) on every row. -/
def G (h : ℝ) (j : ℕ) (v : ℝ) :=
  (2/π) * (∫ ξ in Ioi (0:ℝ), mode h ξ j v)

theorem G_midpoint (hh : 0 < h) :
    G h 0 0 = h^2 / (4 * π) * (Real.log (h/4) + 1/2) :=
  midpoint_value hh

private theorem G_deriv (hh : 0 < h) (j : ℕ) :
    deriv (G h j) = fun v => (2/π) * (∫ ξ in Ioi (0:ℝ), dMode h ξ j v) :=
  funext fun v => ((once hh j v (mode_integrable hh j 0)).2.2.const_mul (2/π)).deriv

private theorem G_deriv2 (hh : 0 < h) (j : ℕ) (v : ℝ) :
    deriv (deriv (G h j)) v = (2/π) * (∫ ξ in Ioi (0:ℝ), dd h ξ j v) := by
  rw [G_deriv hh]
  exact ((twice hh j v).2.const_mul (2/π)).deriv

/-- Equation (4) on the reflecting boundary, with differentiation outside the integral. -/
theorem ghost_eq (hh : 0 < h) (v : ℝ) :
    deriv (deriv (G h 0)) v + 2 * (G h 1 v - G h 0 v)/h^2 = 2 * |v| / h := by
  have h1 : (∫ ξ in Ioi 0, mode h ξ 1 v) =
      ∫ ξ in Ioi 0, mode h ξ 0 v + (force h v ξ - dd h ξ 0 v) * (h^2/2) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ hx => first_eq hh hx v
  erw [integral_add (mode_integrable hh 0 v)
    (((force_int h v).sub (twice hh 0 v).1).mul_const (h^2/2)), integral_mul_const,
    integral_sub (force_int h v) (twice hh 0 v).1] at h1
  rw [G_deriv2 hh, G, G, h1, ← BoundaryTerm.boundary_integral hh v]
  simp_rw [← force.eq_1]
  field_simp
  ring

/-- Equation (4) on every interior row. -/
theorem interior_eq (hh : 0 < h) (j : ℕ) (v : ℝ) :
    deriv (deriv (G h (j+1))) v +
      (G h (j+2) v - 2 * G h (j+1) v + G h j v) / h^2 = 0 := by
  have hn : (∫ ξ in Ioi 0, mode h ξ (j+2) v) =
      ∫ ξ in Ioi 0, 2 * mode h ξ (j+1) v - mode h ξ j v - dd h ξ (j+1) v * h^2 :=
    setIntegral_congr_fun measurableSet_Ioi fun _ hx => next_eq hh hx j v
  erw [integral_sub (((mode_integrable hh (j+1) v).const_mul 2).sub (mode_integrable hh j v))
    ((twice hh (j+1) v).1.mul_const (h^2)), integral_mul_const,
    integral_sub ((mode_integrable hh (j+1) v).const_mul 2) (mode_integrable hh j v),
    integral_const_mul] at hn
  rw [G_deriv2 hh, G, G, G, hn]
  field_simp
  ring

theorem G_differentiable (hh : 0 < h) (j : ℕ) : Differentiable ℝ (G h j) :=
  fun v => ((once hh j v (mode_integrable hh j 0)).2.2.const_mul (2/π)).differentiableAt

theorem G_deriv_differentiable (hh : 0 < h) (j : ℕ) : Differentiable ℝ (deriv (G h j)) := by
  rw [G_deriv hh]
  exact fun v => ((twice hh j v).2.const_mul (2/π)).differentiableAt

theorem G_deriv2_continuous (hh : 0 < h) (j : ℕ) :
    Continuous (deriv (deriv (G h j))) := by
  have hc (n : ℕ) := (G_differentiable hh n).continuous
  cases j
  · rw [show deriv (deriv (G h 0)) = fun v =>
        2 * |v| / h - 2 * (G h 1 v - G h 0 v)/h^2 from
      funext fun v => eq_sub_of_add_eq (ghost_eq hh v)]
    fun_prop
  case succ n =>
    rw [show deriv (deriv (G h (n+1))) = fun v =>
        0 - (G h (n+2) v - 2 * G h (n+1) v + G h n v)/h^2 from
      funext fun v => eq_sub_of_add_eq (interior_eq hh n v)]
    fun_prop

end K3.Green

#print axioms K3.Green.mode_integrable
#print axioms K3.Green.G_midpoint
#print axioms K3.Green.ghost_eq
#print axioms K3.Green.interior_eq
#print axioms K3.Green.G_deriv2_continuous
