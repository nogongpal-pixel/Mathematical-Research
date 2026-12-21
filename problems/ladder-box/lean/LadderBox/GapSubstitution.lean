import LadderBox.ActiveDomination
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Determinant

/-!
# Passing from positive gaps to the open unit cube

The map g ↦ exp(-g/q) has negative diagonal entries in its Jacobian.
We take their absolute values to obtain the product density on the orthant.
-/

noncomputable section
namespace LadderBox
open Finset Matrix MeasureTheory
open scoped Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {q : ℝ}

/-- Coordinate change from a positive gap to its decaying exponential. -/
def gapToCube (q : ℝ) (g : ι → ℝ) (j : ι) : ℝ := Real.exp (-g j / q)

private abbrev gaps (ι : Type*) : Set (ι → ℝ) :=
  Set.univ.pi (fun _ : ι => Set.Ioi (0:ℝ))

private abbrev cube (ι : Type*) : Set (ι → ℝ) :=
  Set.univ.pi (fun _ : ι => Set.Ioo (0:ℝ) 1)

omit [Fintype ι] in
private theorem gap_bij (hq : 0 < q) : Set.BijOn (gapToCube q) (gaps ι) (cube ι) := by
  let inv : (ι → ℝ) → (ι → ℝ) := fun y j => -(q * Real.log (y j))
  have hi : Function.LeftInverse inv (gapToCube q) := by
    intro x
    funext j
    simp [inv, gapToCube, mul_div_cancel₀ _ hq.ne']
  refine ⟨?_, hi.injective.injOn, ?_⟩
  · intro g hg
    exact Set.mem_univ_pi.mpr fun j => ⟨Real.exp_pos _,
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos (Set.mem_univ_pi.mp hg j)) hq)⟩
  · intro y hy
    have hy' := Set.mem_univ_pi.mp hy
    refine ⟨inv y, Set.mem_univ_pi.mpr (fun j => ?_), ?_⟩
    · exact neg_pos.mpr (mul_neg_of_pos_of_neg hq (Real.log_neg (hy' j).1 (hy' j).2))
    · funext j
      simp [gapToCube, inv, mul_div_cancel_left₀ _ hq.ne', Real.exp_log (hy' j).1]

private theorem gap_det (hq : 0 < q) (g : ι → ℝ) :
    DifferentiableAt ℝ (gapToCube q) g ∧
    |(fderiv ℝ (gapToCube q) g).det| * q ^ Fintype.card ι = ∏ j, gapToCube q g j := by
  classical
  let M := diagonal (fun j => -gapToCube q g j / q)
  have hd : HasFDerivAt (gapToCube q) (Matrix.toLin' M).toContinuousLinearMap g := by
    apply hasFDerivAt_pi'.mpr
    intro j
    have hg := (hasFDerivAt_apply (𝕜 := ℝ) j g).neg.mul_const q⁻¹
    have he := (Real.hasDerivAt_exp (-g j * q⁻¹)).comp_hasFDerivAt g hg
    simp only [gapToCube, div_eq_mul_inv]
    convert he using 1
    ext z
    simp [M, mulVec_diagonal, gapToCube, div_eq_mul_inv]
    ring
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin',
    det_diagonal, Finset.abs_prod]
  simp only [abs_div, abs_neg, abs_of_pos hq, gapToCube, abs_of_pos (Real.exp_pos _),
    Finset.prod_div_distrib, prod_const, card_univ, div_mul_cancel₀ _ (pow_ne_zero _ hq.ne')]

private theorem scale_transport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {s t : Set E} (hs : MeasurableSet s)
    {F : E → E} (hb : Set.BijOn F s t) {a : ℝ} (ha : a ≠ 0)
    {w : E → ℝ} (hd : ∀ x, DifferentiableAt ℝ F x ∧ |(fderiv ℝ F x).det| * a = w x)
    (f : E → ℂ) :
    ((∫ x in s, (w x : ℂ) * f (F x) ∂μ) = (a:ℂ) * ∫ y in t, f y ∂μ) ∧
    (IntegrableOn (fun x => (w x : ℂ) * f (F x)) s μ ↔ IntegrableOn f t μ) := by
  have hF : ∀ x ∈ s, HasFDerivWithinAt F (fderiv ℝ F x) s x :=
    fun x _ => (hd x).1.hasFDerivAt.hasFDerivWithinAt
  have eq : (fun x => |(fderiv ℝ F x).det| • ((a:ℂ) * f (F x))) =
      (fun x => (w x : ℂ) * f (F x)) := by
    funext x
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, (hd x).2]
  constructor
  · rw [← integral_const_mul, ← hb.image_eq,
      integral_image_eq_integral_abs_det_fderiv_smul μ hs hF hb.injOn, eq]
  · have hi : IsUnit (a:ℂ) := isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ha)
    rw [← eq, ← integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hs hF hb.injOn
      (fun y => (a:ℂ)*f y), hb.image_eq, IntegrableOn, integrable_const_mul_iff hi]
    rfl

private theorem gap_single (hq : 0 < q) (f : (ι → ℝ) → ℂ) :
    ((∫ g, ((∏ j, gapToCube q g j : ℝ) : ℂ) * f (gapToCube q g) ∂positiveOrthant ι) =
      ((q ^ Fintype.card ι : ℝ) : ℂ) * ∫ y, f y ∂unitCube ι) ∧
    (Integrable (fun g => ((∏ j, gapToCube q g j : ℝ) : ℂ) * f (gapToCube q g))
      (positiveOrthant ι) ↔ Integrable f (unitCube ι)) := by
  letI : Measure.IsAddHaarMeasure (volume : Measure (ι → ℝ)) :=
    isAddHaarMeasure_volume_pi ι
  rw [positiveOrthant, unitCube, ← Measure.restrict_pi_pi, ← Measure.restrict_pi_pi]
  exact scale_transport volume (MeasurableSet.univ_pi (fun _ => measurableSet_Ioi))
    (gap_bij hq) (pow_ne_zero _ hq.ne') (gap_det hq) f

private theorem gap_product (hq : 0 < q) (f : ((κ → ℝ) × (ι → ℝ)) → ℂ) :
    ((∫ w, ((∏ j, gapToCube q w.2 j : ℝ) : ℂ) * f (w.1, gapToCube q w.2)
          ∂(positiveOrthant κ).prod (positiveOrthant ι)) =
      ((q ^ Fintype.card ι : ℝ) : ℂ) * ∫ w, f w ∂ladderMeasure κ ι) ∧
    (Integrable (fun w => ((∏ j, gapToCube q w.2 j : ℝ) : ℂ) * f (w.1, gapToCube q w.2))
       ((positiveOrthant κ).prod (positiveOrthant ι)) ↔ Integrable f (ladderMeasure κ ι)) := by
  letI : Measure.IsAddHaarMeasure (volume : Measure (κ → ℝ)) := isAddHaarMeasure_volume_pi κ
  letI : Measure.IsAddHaarMeasure (volume : Measure (ι → ℝ)) := isAddHaarMeasure_volume_pi ι
  let F : ((κ → ℝ) × (ι → ℝ)) → ((κ → ℝ) × (ι → ℝ)) := Prod.map id (gapToCube q)
  have hb : Set.BijOn F (gaps κ ×ˢ gaps ι) (gaps κ ×ˢ cube ι) :=
    (Set.bijOn_id _).prodMap (gap_bij hq)
  have hd (x : (κ → ℝ) × (ι → ℝ)) : DifferentiableAt ℝ F x ∧
      |(fderiv ℝ F x).det| * q ^ Fintype.card ι = ∏ j, gapToCube q x.2 j := by
    have hm := gap_det hq x.2
    have hi : DifferentiableAt ℝ id x.1 := differentiableAt_id
    have hp := HasFDerivAt.prodMap x hi.hasFDerivAt hm.1.hasFDerivAt
    refine ⟨hp.differentiableAt, ?_⟩
    have he : (fderiv ℝ F x).det =
        (fderiv ℝ id x.1).det * (fderiv ℝ (gapToCube q) x.2).det := by
      rw [show F = Prod.map id (gapToCube q) from rfl, hp.fderiv]
      exact LinearMap.det_prodMap (fderiv ℝ id x.1).toLinearMap
        (fderiv ℝ (gapToCube q) x.2).toLinearMap
    have hid : (fderiv ℝ id x.1).det = 1 := by
      rw [(hasFDerivAt_id _).fderiv]
      exact LinearMap.det_id
    rw [he, hid, one_mul, hm.2]
  have hs₁ : MeasurableSet (gaps κ) := MeasurableSet.univ_pi (fun _ => measurableSet_Ioi)
  have hs₂ : MeasurableSet (gaps ι) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Ioi)
  simp only [ladderMeasure, positiveOrthant, unitCube, ← Measure.restrict_pi_pi,
    Measure.prod_restrict]
  exact scale_transport ((volume : Measure (κ → ℝ)).prod (volume : Measure (ι → ℝ)))
    (hs₁.prod hs₂) hb (pow_ne_zero _ hq.ne') hd f

/-- Changing all the gaps at once, including the case of an empty family. -/
theorem integral_gapToCube (hq : 0 < q) (f : (ι → ℝ) → ℂ) :
    (∫ g, ((∏ j, gapToCube q g j : ℝ) : ℂ) * f (gapToCube q g) ∂positiveOrthant ι) =
      ((q ^ Fintype.card ι : ℝ) : ℂ) * ∫ y, f y ∂unitCube ι :=
  (gap_single hq f).1

theorem integrable_gapToCube_iff (hq : 0 < q) (f : (ι → ℝ) → ℂ) :
    Integrable (fun g => ((∏ j, gapToCube q g j : ℝ) : ℂ) * f (gapToCube q g))
      (positiveOrthant ι) ↔ Integrable f (unitCube ι) :=
  (gap_single hq f).2

/-- The first block of positive variables, normally the Gamma coordinates,
is unchanged. No integrability or measurability assumption on f is needed. -/
theorem integral_gapToCube_prod (hq : 0 < q) (f : ((κ → ℝ) × (ι → ℝ)) → ℂ) :
    (∫ w, ((∏ j, gapToCube q w.2 j : ℝ) : ℂ) * f (w.1, gapToCube q w.2)
          ∂(positiveOrthant κ).prod (positiveOrthant ι)) =
      ((q ^ Fintype.card ι : ℝ) : ℂ) * ∫ w, f w ∂ladderMeasure κ ι :=
  (gap_product hq f).1

theorem integrable_gapToCube_prod_iff (hq : 0 < q) (f : ((κ → ℝ) × (ι → ℝ)) → ℂ) :
    Integrable (fun w => ((∏ j, gapToCube q w.2 j : ℝ) : ℂ) * f (w.1, gapToCube q w.2))
       ((positiveOrthant κ).prod (positiveOrthant ι)) ↔ Integrable f (ladderMeasure κ ι) :=
  (gap_product hq f).2

end LadderBox
end
