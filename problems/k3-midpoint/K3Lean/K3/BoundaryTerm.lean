import K3.Modes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Prod

/-! Evaluate the boundary forcing by a nonnegative Laplace integral. -/

noncomputable section
open Filter MeasureTheory Real Set
open scoped Topology
namespace K3.BoundaryTerm

private def F (t x : ℝ) := t * (1 - cos x) * exp (-(t*x))

private def A (t x : ℝ) :=
  (t^2 * cos x - t * sin x - (1 + t^2)) * exp (-(t*x)) / (1 + t^2)

private def B (x t : ℝ) :=
  -((1 - cos x) * ((t*x)*exp (-(t*x)) + exp (-(t*x)))) / x^2

private lemma Fpos {t : ℝ} (ht : 0 < t) (x : ℝ) : 0 ≤ F t x :=
  mul_nonneg (mul_nonneg ht.le (sub_nonneg.mpr (cos_le_one x))) (exp_pos _).le

private theorem DA (t x : ℝ) : HasDerivAt (A t) (F t x) x :=
  let u := ((Real.hasDerivAt_cos x).const_mul (t^2)).sub
    ((Real.hasDerivAt_sin x).const_mul t)
  let e := (((hasDerivAt_id' x).const_mul t).fun_neg).exp
  (((u.sub_const (1 + t^2)).mul e).div_const (1 + t^2)).congr_deriv (by
    unfold F
    simp only [Pi.sub_apply]
    field_simp
    ring)

private theorem DB {x : ℝ} (hx : 0 < x) (t : ℝ) :
    HasDerivAt (B x) (F t x) t :=
  let a := (hasDerivAt_id' t).mul_const x
  let e := a.fun_neg.exp
  (((((a.fun_mul e).fun_add e).const_mul (1 - cos x)).fun_neg).div_const (x^2)).congr_deriv (by
    unfold F
    field_simp
    ring)

private theorem Blim {x : ℝ} (hx : 0 < x) : Tendsto (B x) atTop (𝓝 0) :=
  let f := tendsto_id.atTop_mul_const hx
  let u := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp f
  let w := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp f)
  by
    unfold B
    simpa [Function.comp_def] using (((u.add w).const_mul (1 - cos x)).neg.div_const (x^2))

private theorem abound {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ‖t^2 * cos x - t * sin x - (1 + t^2)‖ ≤ t^2 + t + (1 + t^2) := by
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
  all_goals simp [Real.norm_eq_abs, abs_of_pos ht, abs_of_pos (by positivity : 0 < 1 + t^2)]
  · exact mul_le_of_le_one_right (sq_nonneg _) (abs_cos_le_one x)
  · exact mul_le_of_le_one_right ht.le (abs_sin_le_one x)

private theorem Alim {t : ℝ} (ht : 0 < t) : Tendsto (A t) atTop (𝓝 0) :=
  let h : Tendsto (fun x => exp (-(t*x))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop ht))
  let a : IsBoundedUnder (· ≤ ·) atTop
      (norm ∘ fun x => t^2 * cos x - t * sin x - (1 + t^2)) :=
    ⟨t^2 + t + (1+t^2), eventually_map.mpr (Eventually.of_forall (abound ht))⟩
  by
    unfold A
    simpa using (isBoundedUnder_le_mul_tendsto_zero a h).div_const (1+t^2)

private theorem intF {t : ℝ} (ht : 0 < t) :
    ∫ x in Ioi 0, F t x = (1+t^2)⁻¹ := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => DA t x) (fun x _ => Fpos ht x) (Alim ht)]
  simp [A]
  rw [neg_div, neg_neg, one_div]

private theorem intF' {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioi 0, F t x = (1-cos x)/x^2 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (g' := fun t => F t x)
    (fun t _ => DB hx t) (fun t ht => Fpos ht x) (Blim hx)]
  simp [B, ← neg_div]

private theorem atanLim : Tendsto arctan atTop (𝓝 (π / 2)) :=
  tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop

private theorem pairInt :
    Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) := by
  refine (integrable_prod_iff (by unfold Function.uncurry F; fun_prop)).mpr ⟨?_, ?_⟩
  · exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
      integrableOn_Ioi_deriv_of_nonneg' (fun x _ => DA t x) (fun x _ => Fpos ht x) (Alim ht)
  refine Integrable.congr
    (integrableOn_Ioi_deriv_of_nonneg' (g' := fun x : ℝ => (1+x^2)⁻¹)
      (fun x _ => hasDerivAt_arctan' x) (fun x _ => by positivity) atanLim) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (intF ht).symm.trans (setIntegral_congr_fun measurableSet_Ioi fun x _ =>
    (Real.norm_of_nonneg (Fpos ht x)).symm)

private theorem unitIntegral : (∫ x in Ioi (0:ℝ), (1 - cos x)/x^2) = π / 2 := by
  calc
    _ = ∫ x in Ioi 0, ∫ t in Ioi 0, F t x :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => (intF' hx).symm
    _ = ∫ t in Ioi 0, ∫ x in Ioi 0, F t x := (integral_integral_swap pairInt).symm
    _ = ∫ t in Ioi (0:ℝ), (1+t^2)⁻¹ :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht => intF ht
    _ = _ := by
      rw [integral_Ioi_of_hasDerivAt_of_nonneg' (g' := fun t : ℝ => (1+t^2)⁻¹)
        (fun t _ => hasDerivAt_arctan' t) (fun t _ => by positivity) atanLim, arctan_zero, sub_zero]

private theorem positiveIntegral {v : ℝ} (hv : 0 < v) :
    (∫ x in Ioi (0:ℝ), (1 - cos (v*x))/x^2) = π * v / 2 := by
  calc
    _ = ∫ x in Ioi (0:ℝ), v^2 * ((1 - cos (v*x))/(v*x)^2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      field_simp
    _ = _ := by
      rw [integral_const_mul, integral_comp_mul_left_Ioi (fun y : ℝ => (1-cos y)/y^2) 0 hv,
        mul_zero, unitIntegral, smul_eq_mul]
      field_simp

theorem cosine_integral (v : ℝ) :
    (∫ ξ in Ioi (0:ℝ), (1 - cos (v*ξ))/ξ^2) = π * |v| / 2 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rw [← positiveIntegral (abs_pos.mpr hv)]
  rcases lt_or_gt_of_ne hv with h | h
  · simp [abs_of_neg h]
  · simp [abs_of_pos h]

/-- Integral of the forcing term in the reflected boundary equation. -/
theorem boundary_integral {h : ℝ} (hh : 0 < h) (v : ℝ) :
    (2/π) * (∫ ξ in Ioi (0:ℝ), 2 * (1 - cos (v*ξ)) / (h*ξ^2)) = 2 * |v| / h := by
  simp_rw [← div_mul_div_comm (2:ℝ) h]
  rw [integral_const_mul, cosine_integral]
  field_simp [Real.pi_pos]

theorem cosine_integrable (v : ℝ) :
    IntegrableOn (fun ξ => (1 - cos (v*ξ))/ξ^2) (Ioi (0:ℝ)) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  by_contra h
  exact (by positivity : π * |v| / 2 ≠ 0) ((cosine_integral v).symm.trans (integral_undef h))

theorem boundary_integrable (h v : ℝ) :
    IntegrableOn (fun ξ => 2 * (1 - cos (v*ξ)) / (h*ξ^2)) (Ioi (0:ℝ)) := by
  simp_rw [← div_mul_div_comm (2:ℝ) h]
  exact Integrable.const_mul (cosine_integrable v) (2/h)

/-- The mixed Laplacian is applied before integration. -/
theorem integrated_ghost {h : ℝ} (hh : 0 < h) (v : ℝ) :
    (2/π) * (∫ ξ in Ioi (0:ℝ), deriv (deriv (Modes.mode h ξ 0)) v +
      2 * (Modes.mode h ξ 1 v - Modes.mode h ξ 0 v) / h^2) = 2 * |v| / h :=
  (congrArg ((2/π) * ·) (setIntegral_congr_fun measurableSet_Ioi
    (fun _ hx => Modes.ghost hh hx v))).trans (boundary_integral hh v)

end K3.BoundaryTerm

#print axioms K3.BoundaryTerm.cosine_integral
#print axioms K3.BoundaryTerm.boundary_integrable
#print axioms K3.BoundaryTerm.boundary_integral
#print axioms K3.BoundaryTerm.integrated_ghost
