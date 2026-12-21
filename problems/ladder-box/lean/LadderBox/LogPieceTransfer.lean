import LadderBox.LogSpacing
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Integrating a pointwise complex-valued sector identity. -/
noncomputable section
namespace LadderBox.Ordered
open MeasureTheory OrderedGaps

variable {n : ℕ}

/-- The inequalities in the pointwise sector calculation hold almost everywhere
for the product measure in ordinary gaps. -/
theorem ae_gapMeasure (n : ℕ) :
    ∀ᵐ z ∂gapMeasure n, (∀ i, 0 < z.1 i) ∧ (∀ i, 0 < z.2 i) :=
  (Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
    (ae_positiveOrthant (Option (Fin (n+1))))).and
  (Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
    (ae_positiveOrthant (Gap (n+1))))

/-- Convert a pointwise identity valid for positive times and nonnegative
spacings into the two statements needed for a normalized sector. The real
scalar a allows the outer factor to remain outside the integral. -/
theorem logPiece_transfer (c : Counts n) {a : ℝ} (ha : a ≠ 0)
    (f : P n → ℝ) (g : Reindexed n → ℂ)
    (he : ∀ (t : Times n) (v : Tagged n), (∀ i, 0 < t i) → (∀ i, 0 ≤ v i) →
      ((a * f (position v false c.1.val,position v true c.2.val,t ∘ some,t none) : ℝ) : ℂ) =
        g (t,v)) :
    (IntegrableOn f (logPiece c) ↔ Integrable g (gapMeasure n)) ∧
    ((a * ∫ p in logPiece c, f p : ℝ) : ℂ) = ∫ z, g z ∂gapMeasure n := by
  let F : Reindexed n → ℝ := f ∘ enterPiece c
  have hfg : (fun z => ((a * F z : ℝ) : ℂ)) =ᵐ[gapMeasure n] g := by
    filter_upwards [ae_gapMeasure n] with z hz
    simp only [F,Function.comp_apply,enterPiece_apply]
    exact he z.1 z.2 hz.1 (fun i => (hz.2 i).le)
  have hi : Integrable F (gapMeasure n) ↔ IntegrableOn f (logPiece c) :=
    (enterPiece_preserving c).integrable_comp_emb (enterPiece c).measurableEmbedding
  constructor
  · rw [← hi, ← integrable_congr hfg]
    constructor
    · intro h
      exact (h.const_mul a).ofReal
    · intro h
      exact (integrable_smul_iff ha F).mp h.re
  · rw [← (enterPiece_preserving c).integral_comp (enterPiece c).measurableEmbedding f,
      ← integral_const_mul, ← integral_complex_ofReal]
    exact integral_congr_ae hfg

end LadderBox.Ordered
