/-
Model ID: GPT-6 (exact ID unavailable)
The group test with the two canonical Haar measures, without measure hypotheses.
-/
import Iwasawa
import GroupHaar

noncomputable section
namespace BKN.Five
open MeasureTheory Filter Topology
local instance : MeasurableSpace G := borel G
local instance : BorelSpace G := ⟨rfl⟩
attribute [local instance] groupLeft groupSFinite

def compactHaar : Measure G := groupHaar.restrict {g | K g}

lemma compactProbability : IsProbabilityMeasure compactHaar :=
  ⟨(Measure.restrict_apply_univ _).trans groupMass⟩

lemma compactSupport : ∀ᵐ k ∂compactHaar, K k := ae_restrict_mem kOpen.measurableSet

attribute [local instance] compactProbability

theorem haarIwasawa : Iwasawa groupHaar :=
  iwasawa_of_mass groupHaar kOpen.measurableSet groupMass

theorem haarFails (χ : Character) : ¬ ZetaCondition groupHaar compactHaar testFn χ :=
  failsZeta groupHaar compactHaar haarIwasawa compactSupport χ

theorem haarWitness {ι : Type} (M : Set (Space × (ι → F))) (hM : IsClosed M)
    (hm : MonicCoordinates M) (lift : G → M) (hl : ∀ g, (lift g).val.1 = project g) :
    ∃ U : Set M, IsCompact U ∧ IsClopen U ∧
        HasCompactSupport (U.indicator (fun _ => (1 : ℂ))) ∧
        (∀ x : M, ∀ᶠ y in 𝓝 x, U.indicator (fun _ => (1 : ℂ)) y =
          U.indicator (fun _ => (1 : ℂ)) x) ∧
        ∀ χ : Character, ¬ ZetaCondition groupHaar compactHaar
          (U.indicator (fun _ => (1 : ℂ)) ∘ lift) χ :=
  groupWitness groupHaar compactHaar M hM hm lift hl haarIwasawa compactSupport

end BKN.Five
#print axioms BKN.Five.haarIwasawa
#print axioms BKN.Five.haarFails
#print axioms BKN.Five.haarWitness
