import LadderBox.FoldJoint

/-! # Joint absolute convergence of the three-variable integrals across zero -/
namespace LadderBox.Double
noncomputable section
open MeasureTheory Set

def jointRow (x : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (w : ℝ × (ℝ × ℝ)) :=
  p w.1 * f (w.1/x) w.2.1 w.2.2

variable {x : ℝ}

theorem jointRow_integrable (hx : 0 < x) (f : ℝ → ℝ → ℝ → ℝ)
    (hm : Measurable (jointRow x f))
    (hs : ∀ a, 0 < a → OneSign (f a))
    (hu : ∀ a, 0 < a → Integrable (Function.uncurry (f a)) squareMeasure)
    (hr : IntegrableOn (fun r => p r * squareMean (f (r/x))) (Ioi 0)) :
    Integrable (jointRow x f) (Ratio.ray.prod squareMeasure) := by
  have he : ∀ᵐ r ∂Ratio.ray, 0 < r / x :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ h => div_pos h hx
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨he.mono fun r h => (hu _ h).const_mul (p r), ?_⟩
  refine hr.integrable.norm.congr (he.mono fun r h => ?_)
  simp only [jointRow, norm_mul, integral_const_mul, (hs _ h).norm_squareMean (hu _ h)]

theorem jointRow_integral (hx : 0 < x) {f : ℝ → ℝ → ℝ → ℝ}
    (hu : ∀ a, 0 < a → Integrable (Function.uncurry (f a)) squareMeasure)
    (hi : Integrable (jointRow x f) (Ratio.ray.prod squareMeasure)) :
    (∫ w, jointRow x f w ∂(Ratio.ray.prod squareMeasure)) =
      ∫ r in Ioi (0 : ℝ), p r * squareMean (f (r/x)) := by
  rw [integral_prod _ hi]
  refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
  simp only [jointRow, integral_const_mul, squareMean_eq_integral
    (hu _ (div_pos (show 0 < r from hr) hx))]

theorem jointRow_three (hx : 0 < x) :
    Integrable (jointRow x rowThree) (Ratio.ray.prod squareMeasure) :=
  jointRow_integrable hx rowThree (by unfold jointRow p rowThree; fun_prop)
    (fun _ => rowThree_sign) (fun _ => rowThree_integrable) (rowThree_average_integrable hx)

theorem jointRow_five (hx : 0 < x) :
    Integrable (jointRow x rowFive) (Ratio.ray.prod squareMeasure) :=
  jointRow_integrable hx rowFive (by unfold jointRow p rowFive; fun_prop)
    (fun _ => rowFive_sign) (fun _ => rowFive_integrable) (rowFive_average_integrable hx)

theorem jointRow_ten (hx : 0 < x) :
    Integrable (jointRow x rowTen) (Ratio.ray.prod squareMeasure) :=
  jointRow_integrable hx rowTen (by unfold jointRow p rowTen; fun_prop)
    (fun _ => rowTen_sign) (fun _ => rowTen_integrable) (rowTen_average_integrable hx)

theorem joint_average_rows (hx : 0 < x) :
    (∫ w, jointRow x rowThree w ∂(Ratio.ray.prod squareMeasure)) +
    2 * (∫ w, jointRow x rowFive w ∂(Ratio.ray.prod squareMeasure)) +
    (∫ w, jointRow x rowTen w ∂(Ratio.ray.prod squareMeasure)) =
    2 * Sector.zetaNat 3 - (Real.log x)^3/6 - H x := by
  rw [jointRow_integral hx (fun _ => rowThree_integrable) (jointRow_three hx),
    jointRow_integral hx (fun _ => rowFive_integrable) (jointRow_five hx),
    jointRow_integral hx (fun _ => rowTen_integrable) (jointRow_ten hx)]
  exact average_rows hx

end
end LadderBox.Double
