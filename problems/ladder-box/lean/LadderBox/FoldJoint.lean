import LadderBox.FoldAverage
import LadderBox.GammaRatio
import LadderBox.CubePair
import LadderBox.RowValue

/-! # Product integrals for the three interactions across zero -/
namespace LadderBox.Double
noncomputable section
open MeasureTheory Real Set
local notation "U" => Ioo (0 : ℝ) 1

/-- For a fixed parameter the sign is constant throughout the open square. -/
def OneSign (g : ℝ → ℝ → ℝ) : Prop :=
  (∀ s t : ℝ, 0 < s → 0 < t → 0 ≤ g s t) ∨
    (∀ s t : ℝ, 0 < s → 0 < t → g s t ≤ 0)

private theorem quotient_sign {u v : ℝ → ℝ → ℝ}
    (hu : ∀ s t : ℝ, 0 < s → 0 < t → 0 < u s t)
    (hv : ∀ s t : ℝ, 0 < s → 0 < t → 0 < v s t)
    (c : ℝ) (he : ∀ s t, u s t - v s t = c * (s*t)) :
    OneSign (fun s t => log (u s t / v s t) / (s*t)) := by
  rcases le_total 0 c with h | h
  · left
    intro s t hs ht
    refine div_nonneg (log_nonneg ((one_le_div (hv _ _ hs ht)).mpr (sub_nonneg.mp ?_)))
      (by positivity)
    rw [he]
    positivity
  · right
    intro s t hs ht
    refine div_nonpos_of_nonpos_of_nonneg
      (log_nonpos (div_pos (hu _ _ hs ht) (hv _ _ hs ht)).le
        ((div_le_one (hv _ _ hs ht)).mpr (sub_nonpos.mp ?_))) (by positivity)
    rw [he]
    exact mul_nonpos_of_nonpos_of_nonneg h (mul_pos hs ht).le

variable {a x : ℝ}

theorem rowThree_sign (ha : 0 < a) : OneSign (rowThree a) :=
  quotient_sign (u := fun s t => 1+(s+t+s*t)/a) (v := fun s t => (1+s/a)*(1+t/a))
    (fun _ _ hs ht => by positivity) (fun _ _ hs ht => by positivity)
    ((a-1)/a^2) (fun s t => by field_simp; ring)

theorem rowFive_sign (ha : 0 < a) : OneSign (rowFive a) :=
  quotient_sign (u := fun s t => 1+t+s*t+a*s) (v := fun s t => (1+t)*(1+a*s))
    (fun _ _ hs ht => by positivity) (fun _ _ hs ht => by positivity)
    (1-a) (fun s t => by ring)

theorem rowTen_sign (ha : 0 < a) : OneSign (rowTen a) :=
  quotient_sign (u := fun s t => 1+s+t+a*s*t) (v := fun s t => (1+s)*(1+t))
    (fun _ _ hs ht => by positivity) (fun _ _ hs ht => by positivity)
    (a-1) (fun s t => by ring)

theorem squareMean_eq_integral {g : ℝ → ℝ → ℝ}
    (hi : Integrable (Function.uncurry g) squareMeasure) :
    squareMean g = ∫ w, g w.1 w.2 ∂squareMeasure :=
  (integral_prod _ hi).symm

theorem OneSign.norm_squareMean {g : ℝ → ℝ → ℝ}
    (hs : OneSign g) (hi : Integrable (Function.uncurry g) squareMeasure) :
    ‖squareMean g‖ = ∫ w, ‖g w.1 w.2‖ ∂squareMeasure := by
  have hu : ∀ᵐ t ∂unitIntervalMeasure, t ∈ U := ae_restrict_mem measurableSet_Ioo
  have hp : ∀ᵐ w ∂squareMeasure, 0 < w.1 ∧ 0 < w.2 :=
    ((Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hu).and
      (Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hu)).mono fun w h =>
        ⟨h.1.1, h.2.1⟩
  rw [squareMean_eq_integral hi]
  simp only [Real.norm_eq_abs]
  rcases hs with hs | hs
  · have hh := hp.mono fun w h => hs _ _ h.1 h.2
    rw [abs_of_nonneg (integral_nonneg_of_ae hh)]
    exact integral_congr_ae (hh.mono fun _ h => (abs_of_nonneg h).symm)
  · have hh := hp.mono fun w h => hs _ _ h.1 h.2
    rw [abs_of_nonpos (integral_nonpos_of_ae hh), ← integral_neg]
    exact integral_congr_ae (hh.mono fun _ h => (abs_of_nonpos h).symm)


variable {ι κ : Type*} [Fintype ι] [Fintype κ] {j k : ι} {b c : κ}

def rowLift (x : ℝ) (j k : ι) (b c : κ) (f : ℝ → ℝ → ℝ → ℝ)
    (w : (κ → ℝ) × (ι → ℝ)) : ℝ :=
  (∏ i, exp (-w.1 i)) * f (w.1 b / w.1 c / x) (w.2 j) (w.2 k)

theorem row_transport (hx : 0 < x) (hi : j ≠ k) (ha : b ≠ c) (f : ℝ → ℝ → ℝ → ℝ)
    (hm : Measurable (fun v : (ℝ × ℝ) × ℝ => f v.1.1 v.1.2 v.2))
    (hs : ∀ a, 0 < a → OneSign (f a))
    (hu : ∀ a, 0 < a → Integrable (Function.uncurry (f a)) squareMeasure)
    (hr : IntegrableOn (fun r => p r * squareMean (f (r/x))) (Ioi 0)) :
    Integrable (rowLift x j k b c f) (ladderMeasure κ ι) ∧
    (∫ w, rowLift x j k b c f w ∂ladderMeasure κ ι) =
      ∫ r in Ioi (0 : ℝ), p r * squareMean (f (r/x)) := by
  let g := fun r => squareMean (f (r/x))
  have hg : Measurable g := (squareMean_measurable hm).comp (measurable_id.div measurable_const)
  have hi' : Integrable (fun r => g r / (1+r)^2) Ratio.ray := by
    simpa only [g, div_eq_inv_mul, p, IntegrableOn, Ratio.ray] using hr
  have hj := (Ratio.joint_integrable_iff hg).mpr hi'
  have hw : Measurable (rowLift x j k b c f) := by
    have hm' := hm.comp (show Measurable (fun w : (κ → ℝ) × (ι → ℝ) =>
      ((w.1 b / w.1 c / x, w.2 j), w.2 k)) by fun_prop)
    exact (show Measurable (fun w : (κ → ℝ) × (ι → ℝ) => ∏ i, exp (-w.1 i)) by
      fun_prop).mul hm'
  have he : ∀ᵐ w ∂positiveOrthant κ, 0 < w b / w c / x :=
    (ae_positiveOrthant κ).mono fun w h => div_pos (div_pos (h b) (h c)) hx
  have hk : Integrable (rowLift x j k b c f) (ladderMeasure κ ι) := by
    refine (integrable_prod_iff hw.aestronglyMeasurable).mpr ⟨he.mono fun w h =>
      ((cubePair_preserving hi).integrable_comp_of_integrable (hu _ h)).const_mul (∏ i, exp (-w i)), ?_⟩
    refine (Ratio.product_joint_integrable ha hj).norm.congr (he.mono fun w h => ?_)
    simp only [rowLift, g, norm_mul, integral_const_mul]
    rw [(hs _ h).norm_squareMean (hu _ h)]
    exact congrArg (‖∏ i, exp (-w i)‖ * ·) (cubePair_integral hi (hu _ h).norm).symm
  refine ⟨hk, ?_⟩
  rw [integral_prod _ hk]
  calc
    _ = ∫ w, (∏ i, exp (-w i)) * g (w b / w c) ∂positiveOrthant κ := by
      refine integral_congr_ae (he.mono fun w h => ?_)
      simp only [rowLift, integral_const_mul, g, squareMean_eq_integral (hu _ h)]
      exact congrArg ((∏ i, exp (-w i)) * ·) (cubePair_integral hi (hu _ h))
    _ = _ := by
      rw [Ratio.product_joint_eq ha hj, Ratio.expectation hg hi']
      simp only [p, Ratio.ray, g, div_eq_inv_mul]

end
end LadderBox.Double
