import LadderBox.LogReindex

/-!
Fixed sign sectors of the logarithmic Schwinger integral. Coordinates
are reindexed by a measurable equivalence, then the signed outward
spacings are converted to positions by a volume-preserving linear map.
-/
noncomputable section
namespace LadderBox.Ordered
open MeasureTheory OrderedGaps
open scoped ENNReal

variable {n : ℕ}

def rebuild (c : Counts n) : Tagged n ≃ᵐ Tagged n :=
  (LinearEquiv.ofBijective (reconstruct (countTag c) (n+1))
    ⟨(spacing_leftInverse (countTag_le c)).injective,
      (spacing_rightInverse (countTag_le c)).surjective⟩).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

theorem rebuild_apply (c : Counts n) (g : Tagged n) (a) :
    rebuild c g a = position g a.1 (countTag c a.1) a.2 := reconstruct_apply _ _ _

theorem rebuild_preserving (c : Counts n) :
    MeasurePreserving (rebuild c) (positiveOrthant (Gap (n+1)))
      (volume.restrict (logSector (countTag c) (n+1))) := by
  refine ⟨(rebuild c).measurable,?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (rebuild c).measurable, spacing_lintegral (countTag_le c),
    positiveOrthant, ← Measure.restrict_pi_pi]
  rfl

def gapMeasure (n : ℕ) : Measure (Reindexed n) :=
  (positiveOrthant (Option (Fin (n+1)))).prod (positiveOrthant (Gap (n+1)))

def enterPiece (c : Counts n) : Reindexed n ≃ᵐ P n :=
  ((MeasurableEquiv.refl (Times n)).prodCongr (rebuild c)).trans (arrange n)

theorem enterPiece_apply (c : Counts n) (z : Reindexed n) :
    enterPiece c z = (position z.2 false c.1.val, position z.2 true c.2.val,
      z.1 ∘ some, z.1 none) := by
  change arrange n (z.1,rebuild c z.2) = _
  rw [arrange_apply]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    exact rebuild_apply c z.2 (false,i)
  · funext i
    exact rebuild_apply c z.2 (true,i)

theorem enterPiece_preserving (c : Counts n) :
    MeasurePreserving (enterPiece c) (gapMeasure n) (volume.restrict (logPiece c)) := by
  have hb : MeasurePreserving ((MeasurableEquiv.refl (Times n)).prodCongr (rebuild c))
      (gapMeasure n) ((positiveOrthant (Option (Fin (n+1)))).prod
        (volume.restrict (logSector (countTag c) (n+1)))) :=
    (MeasurePreserving.id _).prod (rebuild_preserving c)
  exact hb.trans (arrange_restricted c)

theorem logPiece_lintegral (c : Counts n) (f : P n → ℝ≥0∞) :
    ∫⁻ u in logPiece c, f u =
      ∫⁻ z, f (position z.2 false c.1.val,position z.2 true c.2.val,
        z.1 ∘ some,z.1 none) ∂((positiveOrthant (Option (Fin (n+1)))).prod
          (positiveOrthant (Gap (n+1)))) := by
  rw [← (enterPiece_preserving c).lintegral_comp_emb (enterPiece c).measurableEmbedding f]
  simp only [enterPiece_apply, gapMeasure]

variable {F : Type*} [NormedAddCommGroup F]

theorem logPiece_integrable_iff (c : Counts n) (f : P n → F) :
    IntegrableOn f (logPiece c) ↔ Integrable (fun z =>
      f (position z.2 false c.1.val,position z.2 true c.2.val,
        z.1 ∘ some,z.1 none)) ((positiveOrthant (Option (Fin (n+1)))).prod
          (positiveOrthant (Gap (n+1)))) := by
  rw [IntegrableOn, ← (enterPiece_preserving c).integrable_comp_emb
    (enterPiece c).measurableEmbedding]
  simp only [Function.comp_def,enterPiece_apply,gapMeasure]

theorem logPiece_integral [NormedSpace ℝ F] (c : Counts n) (f : P n → F) :
    ∫ u in logPiece c, f u =
      ∫ z, f (position z.2 false c.1.val,position z.2 true c.2.val,
        z.1 ∘ some,z.1 none) ∂((positiveOrthant (Option (Fin (n+1)))).prod
          (positiveOrthant (Gap (n+1)))) := by
  rw [← (enterPiece_preserving c).integral_comp (enterPiece c).measurableEmbedding f]
  simp only [enterPiece_apply, gapMeasure]

end LadderBox.Ordered
