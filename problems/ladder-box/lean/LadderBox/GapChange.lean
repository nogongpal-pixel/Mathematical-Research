import LadderBox.GapMatrix
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Spacings as a volume-preserving change of variables on a sign sector
-/

namespace LadderBox.OrderedGaps

open MeasureTheory
open scoped ENNReal

variable {n : ℕ} {c : Bool → ℕ} (hc : ∀ b, c b ≤ n)

/-- The inverse takes differences outwards, starting at zero on each side. -/
noncomputable def spacing (hc : ∀ b, c b ≤ n) (x : Gap n → ℝ) (a : Gap n) : ℝ :=
  if a.2.val < c a.1 then
    if h : a.2.val + 1 < c a.1 then
      x (a.1, ⟨a.2.val + 1, h.trans_le (hc a.1)⟩) - x a
    else -x a
  else
    if h : c a.1 < a.2.val then
      x a - x (a.1, ⟨a.2.val - 1, by omega⟩)
    else x a

theorem spacing_leftInverse : Function.LeftInverse (spacing hc) (reconstruct c n) :=
  fun g => funext fun a => by
    simp only [spacing, reconstruct_apply]
    split_ifs with h₁ h₂ h₃
    · exact position_adjacent_neg _ _ g rfl h₂
    · rw [position_first_neg _ _ g (show a.2.val + 1 = c a.1 by omega), neg_neg]
    · exact position_adjacent_pos a.1 (c a.1) (i := ⟨a.2.val - 1, by omega⟩)
        (j := a.2) g (by simp; omega) (by simp; omega)
    · exact position_first_pos a.1 (c a.1) g (by omega)

theorem spacing_rightInverse : Function.RightInverse (spacing hc) (reconstruct c n) :=
  (spacing_leftInverse hc).rightInverse_of_surjective
    (LinearMap.surjective_of_injective (spacing_leftInverse hc).injective)

def positiveGaps (n : ℕ) : Set (Gap n → ℝ) :=
  Set.univ.pi fun _ => Set.Ioi 0

def logSector (c : Bool → ℕ) (n : ℕ) : Set (Gap n → ℝ) :=
  {x | ∀ b, StrictMono (fun i => x (b, i)) ∧
    (∀ i : Fin n, i.val < c b → x (b, i) < 0) ∧
    (∀ i : Fin n, c b ≤ i.val → 0 < x (b, i))}

theorem spacing_pos {x : Gap n → ℝ} (hx : x ∈ logSector c n) :
    spacing hc x ∈ positiveGaps n :=
  Set.mem_univ_pi.mpr fun a =>
    let h := hx a.1
    show 0 < spacing hc x a from by
      unfold spacing
      split_ifs with h₁ h₂ h₃
      · exact sub_pos.mpr (h.1 (show a.2 < (⟨a.2.val + 1, h₂.trans_le (hc a.1)⟩ : Fin n) from Nat.lt_succ_self a.2.val))
      · exact neg_pos.mpr (h.2.1 _ h₁)
      · exact sub_pos.mpr (h.1 (show (⟨a.2.val - 1, by omega⟩ : Fin n) < a.2 from
          Nat.sub_lt (show 0 < a.2.val by omega) Nat.one_pos))
      · exact h.2.2 _ (le_of_not_gt h₁)

include hc in
theorem spacing_bijOn : Set.BijOn (reconstruct c n) (positiveGaps n) (logSector c n) :=
  have hm : Set.MapsTo (reconstruct c n) (positiveGaps n) (logSector c n) :=
    fun g hg b =>
      have hp : ∀ a, 0 < g a := Set.mem_univ_pi.mp hg
      by simpa only [reconstruct_apply] using
        (show StrictMono (position g b (c b)) ∧
          (∀ i : Fin n, i.val < c b → position g b (c b) i < 0) ∧
          (∀ i : Fin n, c b ≤ i.val → 0 < position g b (c b) i) from
          ⟨position_strictMono hp b _, fun _ => position_neg hp b _, fun _ => position_pos hp b _⟩)
  ⟨hm, (spacing_leftInverse hc).injective.injOn,
    fun x hx => ⟨spacing hc x, spacing_pos hc hx, spacing_rightInverse hc x⟩⟩

theorem reconstruct_det (c : Bool → ℕ) (n : ℕ) :
    |LinearMap.det (reconstruct c n)| = 1 := by
  rw [reconstruct, LinearMap.det_toLin', gapMatrix_det]

local instance : Measure.IsAddHaarMeasure (volume : Measure (Gap n → ℝ)) :=
  isAddHaarMeasure_volume_pi (Gap n)

private theorem spacing_deriv (c : Bool → ℕ) (g : Gap n → ℝ) :
    HasFDerivWithinAt (reconstruct c n) (reconstruct c n).toContinuousLinearMap
      (positiveGaps n) g :=
  (reconstruct c n).toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt

theorem positiveGaps_measurable (n : ℕ) : MeasurableSet (positiveGaps n) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioi

include hc in
theorem spacing_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : (Gap n → ℝ) → F) :
    ∫ x in logSector c n, f x = ∫ g in positiveGaps n, f (reconstruct c n g) :=
  have hd : |(reconstruct c n).toContinuousLinearMap.det| = 1 := reconstruct_det c n
  by rw [← (spacing_bijOn hc).image_eq,
    integral_image_eq_integral_abs_det_fderiv_smul volume (positiveGaps_measurable n)
      (fun g _ => spacing_deriv c g) (spacing_bijOn hc).injOn]
     simp only [hd, one_smul]

include hc in
theorem spacing_lintegral (f : (Gap n → ℝ) → ℝ≥0∞) :
    ∫⁻ x in logSector c n, f x = ∫⁻ g in positiveGaps n, f (reconstruct c n g) :=
  have hd : |(reconstruct c n).toContinuousLinearMap.det| = 1 := reconstruct_det c n
  by rw [← (spacing_bijOn hc).image_eq,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (positiveGaps_measurable n)
      (fun g _ => spacing_deriv c g) (spacing_bijOn hc).injOn]
     simp only [hd, ENNReal.ofReal_one, one_mul]

include hc in
theorem spacing_integrable_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : (Gap n → ℝ) → F) :
    IntegrableOn f (logSector c n) ↔
    IntegrableOn (fun g => f (reconstruct c n g)) (positiveGaps n) :=
  have hd : |(reconstruct c n).toContinuousLinearMap.det| = 1 := reconstruct_det c n
  by rw [← (spacing_bijOn hc).image_eq,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (positiveGaps_measurable n)
      (fun g _ => spacing_deriv c g) (spacing_bijOn hc).injOn]
     simp only [hd, one_smul]

end LadderBox.OrderedGaps
