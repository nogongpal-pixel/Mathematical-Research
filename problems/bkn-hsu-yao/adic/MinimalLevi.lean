/-
Model ID: GPT-6 (exact ID unavailable)
A simultaneous obstruction for all smooth group twists. The ambient
spectral space can be any subspace satisfying the required minimal-Levi
tests. The statement does not require a full local Langlands formalism.
-/
import Tate
import Induced

noncomputable section
namespace BKN.Five
open MeasureTheory Filter Topology
local instance : MeasurableSpace G := borel G
local instance : BorelSpace G := ⟨rfl⟩

abbrev SectionFamily := ℂ → ℂ → ℂ → G → ℂ

/-- Compact-picture pairing of a vector with a dual vector after translation. -/
def coefficient (V W : SectionFamily) (X Y Z : ℂ) (g : G) : ℂ :=
  ∫ k, V X Y Z (k*g) * W X Y Z k ∂compactHaar

/-- Necessary minimal torus tests with unitary central datum and trivial
other unit characters. The polynomial can depend on the datum and vectors. -/
def MinimalLevi (f : G → ℂ) : Prop :=
  ∀ ω : UnitDatum, AllowedDatum ω → ∀ V W : SectionFamily, AdmissiblePair ω V W →
    ∃ (s : Finset Expo) (p : Expo → ℂ),
      ∀ Y Z : Circle, ∀ᶠ X : ℂ in 𝓝[≠] 0,
        Integrable (fun g => f g * coefficient V W X Y Z g) groupHaar ∧
        (∫ g, f g * coefficient V W X Y Z g ∂groupHaar) * tateProduct ω X Y Z =
          laurent s p X Y Z

def twist (χ : Character) (f : G → ℂ) : G → ℂ := fun g => (χ g : ℂ) * f g

lemma necessary_scalar {χ : Character} (hs : SmoothTwist χ) (f : G → ℂ)
    (h : MinimalLevi (twist χ f)) : ScalarTest f χ := by
  have hω : AllowedDatum (inducing χ) := datum_valid hs (inducing_apply χ)
  obtain ⟨s,p,hp⟩ := h (inducing χ) hω _ _ (pair_admissible χ hs)
  refine ⟨s,p,fun Y Z => ?_⟩
  filter_upwards [hp Y Z] with X hX
  have he : (fun g => twist χ f g * coefficient (vSection χ) (wSection χ) X Y Z g) =
      scalarIntegrand f χ X Y Z := by
    funext g
    apply congrArg ((χ g : ℂ) * f g * ·)
    exact integral_congr_ae (compactSupport.mono fun k hk => pair_identity χ X Y Z g k hk)
  rw [he, tate_eq (inducing_apply χ) hω] at hX
  exact hX

def CompactTest (f : normalModel → ℂ) : Prop :=
  HasCompactSupport f ∧ ∀ x, ∀ᶠ y in 𝓝 x, f y = f x

theorem minimalLeviObstruction :
    CompactTest normalIndicator ∧
      ∀ χ : Character, SmoothTwist χ →
        ¬ MinimalLevi (twist χ (normalIndicator ∘ normalMap)) := by
  obtain ⟨_,_,hc,hl,hf⟩ := normalObstruction
  exact ⟨⟨hc,hl⟩,fun χ hs h => hf χ (necessary_scalar hs _ h)⟩

/-- No smooth twist can put all compact tests on this model into even
the space defined by the indicated subfamily of spectral tests. -/
theorem noCentralInclusion :
    ¬ ∃ χ : Character, SmoothTwist χ ∧
      ∀ f : normalModel → ℂ, CompactTest f → MinimalLevi (twist χ (f ∘ normalMap)) := by
  rintro ⟨χ,hs,h⟩
  exact minimalLeviObstruction.2 χ hs (h normalIndicator minimalLeviObstruction.1)

theorem noCentralInclusion_of_tests (S : Set (G → ℂ)) (hS : ∀ f ∈ S, MinimalLevi f) :
    ¬ ∃ χ : Character, SmoothTwist χ ∧
      ∀ f : normalModel → ℂ, CompactTest f → twist χ (f ∘ normalMap) ∈ S := by
  rintro ⟨χ,hs,h⟩
  exact noCentralInclusion ⟨χ,hs,fun f hf => hS _ (h f hf)⟩

end BKN.Five
#print axioms BKN.Five.necessary_scalar
#print axioms BKN.Five.minimalLeviObstruction
#print axioms BKN.Five.noCentralInclusion
#print axioms BKN.Five.noCentralInclusion_of_tests
