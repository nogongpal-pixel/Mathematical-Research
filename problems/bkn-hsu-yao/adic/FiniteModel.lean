/-
Model ID: GPT-6 (exact ID unavailable)
Pulling the explicit integral obstruction through a closed affine model
whose extra coordinates are integral over the ambient coordinate space.
-/
import Witness

noncomputable section
namespace BKN.Five

/-- A bound for a root of a monic equation of degree n+1. -/
theorem monicRootBound {n : ℕ} (a : Fin (n+1) → F) (y : F)
    (h : y^(n+1) + ∑ j, a j * y^(j.val) = 0) :
    ‖y‖ ≤ max 1 (∑ j, ‖a j‖) := by
  by_contra! hlt
  have h₁ : 1 < ‖y‖ := (max_lt_iff.mp hlt).1
  have h₂ : (∑ j, ‖a j‖) < ‖y‖ := (max_lt_iff.mp hlt).2
  have hpow : 0 < ‖y‖^n := pow_pos (zero_lt_one.trans h₁) n
  have he := eq_neg_of_add_eq_zero_left h
  have bad : ‖y‖^(n+1) < ‖y‖^(n+1) := calc
    _ = ‖y^(n+1)‖ := (norm_pow _ _).symm
    _ = ‖∑ j, a j * y^(j.val)‖ := by rw [he, norm_neg]
    _ ≤ ∑ j, ‖a j * y^(j.val)‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖a j‖ * ‖y‖^n := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁.le j.is_le) (norm_nonneg _)
    _ = (∑ j, ‖a j‖) * ‖y‖^n := (Finset.sum_mul _ _ _).symm
    _ < ‖y‖ * ‖y‖^n := mul_lt_mul_of_pos_right h₂ hpow
    _ = ‖y‖^(n+1) := (pow_succ' _ _).symm
  exact lt_irrefl _ bad

variable {ι : Type}

/-- Each coordinate satisfies a fixed monic equation over the base.
    The degree and the continuous coefficient functions may depend on i. -/
def MonicCoordinates (X : Set (Space × (ι → F))) : Prop :=
  ∀ i : ι, ∃ (n : ℕ) (a : Fin (n+1) → Space → F),
    (∀ j, Continuous (a j)) ∧ ∀ p ∈ X,
      (p.2 i)^(n+1) + ∑ j, a j p.1 * (p.2 i)^(j.val) = 0

variable {X : Set (Space × (ι → F))} {S : Set Space}

theorem MonicCoordinates.bound (h : MonicCoordinates X) (hS : IsCompact S) (i : ι) :
    ∃ R : ℝ, ∀ p ∈ X, p.1 ∈ S → ‖p.2 i‖ ≤ R := by
  obtain ⟨n, a, ha, he⟩ := h i
  have cont : Continuous (fun x => ∑ j, ‖a j x‖) :=
    continuous_finset_sum _ fun j _ => (ha j).norm
  obtain ⟨r, hr⟩ := hS.bddAbove_image cont.continuousOn
  refine ⟨max 1 r, fun p hp hx => ?_⟩
  exact (monicRootBound (fun j => a j p.1) _ (he p hp)).trans
    (max_le_max le_rfl (hr ⟨p.1, hx, rfl⟩))

/-- Compactness of the inverse image in the subspace topology.
    The product argument works in particular for any finite coordinate list. -/
theorem MonicCoordinates.compactPreimage (h : MonicCoordinates X) (hX : IsClosed X)
    (hS : IsCompact S) : IsCompact ((fun p : X => p.val.1) ⁻¹' S) := by
  let R (i : ι) := Classical.choose (h.bound hS i)
  let K := Set.univ.pi (fun i : ι => Metric.closedBall (0 : F) (R i))
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have he : Subtype.val '' ((fun p : X => p.val.1) ⁻¹' S) =
      X ∩ Prod.fst ⁻¹' S := by
    ext p
    exact ⟨fun ⟨q, hq, eq⟩ => eq ▸ And.intro q.property hq,
      fun hp => ⟨⟨p, hp.1⟩, hp.2, rfl⟩⟩
  rw [Subtype.isCompact_iff, he]
  refine (hS.prod hK).of_isClosed_subset (hX.inter (hS.isClosed.preimage continuous_fst)) ?_
  intro p hp
  refine ⟨hp.2, fun i _ => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact Classical.choose_spec (h.bound hS i) p hp.1 hp.2

def modelBox (X : Set (Space × (ι → F))) : Set X :=
  (fun p : X => p.val.1) ⁻¹' integralBox

theorem modelBox_compact (hX : IsClosed X) (h : MonicCoordinates X) :
    IsCompact (modelBox X) :=
  h.compactPreimage hX integralBox_compact

theorem modelBox_clopen (X : Set (Space × (ι → F))) : IsClopen (modelBox X) :=
  (show IsClopen integralBox from ⟨integralBox_compact.isClosed, integralBox_open⟩).preimage
    continuous_subtype_val.fst

open MeasureTheory Filter Topology
local instance : MeasurableSpace F := borel F

/-- The same signed torus test as in Witness.lean, on a function on G. -/
def groupTerm (f : G → ℂ) (χ : Character) (Y Z : ℂ) (d : ℕ) (i : ℤ × ℤ) : ℂ :=
  (5 : ℂ)^(i.1 + i.2) *
    (∫ p, (χ (sample d i.1 i.2 p) : ℂ) * f (sample d i.1 i.2 p) ∂μ) *
    Y^i.1 * Z^i.2

def GroupPasses (f : G → ℂ) (χ : Character) : Prop :=
  ∃ (s : Finset Expo) (p : Expo → ℂ),
    ∀ Y Z : ℂ, Y ≠ 0 → Z ≠ 0 → ∀ᶠ X : ℂ in 𝓝[≠] 0,
      ∃ (b : ℕ → ℂ) (z : ℂ), (∀ d, HasSum (groupTerm f χ Y Z d) (b d)) ∧
        HasSum (fun d => b d * X^d) z ∧ z * torusInverse χ X Y Z = laurent s p X Y Z

/-- A change of ambient space preserving all the indicator values on the
    group leaves each term of the torus test unchanged. -/
theorem groupTerm_eq {W : Type} (lift : G → W) (U : Set W) (S : Set Space)
    (he : ∀ g, lift g ∈ U ↔ project g ∈ S) (χ : Character) (Y Z : ℂ) (d : ℕ) :
    groupTerm (U.indicator (fun _ => (1 : ℂ)) ∘ lift) χ Y Z d = term S χ Y Z d := by
  have h (g : G) : (U.indicator (fun _ => (1 : ℂ)) ∘ lift) g =
      ((S.indicator (fun _ => (1 : ℝ)) (project g) : ℝ) : ℂ) := by
    rw [Function.comp_apply]
    by_cases hg : project g ∈ S
    · rw [Set.indicator_of_mem ((he g).mpr hg), Set.indicator_of_mem hg, Complex.ofReal_one]
    · rw [Set.indicator_of_notMem (mt (he g).mp hg), Set.indicator_of_notMem hg,
        Complex.ofReal_zero]
  funext i
  simp only [groupTerm, h, term, integral]

theorem groupPasses_iff {W : Type} (lift : G → W) (U : Set W) (S : Set Space)
    (he : ∀ g, lift g ∈ U ↔ project g ∈ S) (χ : Character) :
    GroupPasses (U.indicator (fun _ => (1 : ℂ)) ∘ lift) χ ↔ Passes S χ := by
  simp only [GroupPasses, Passes, groupTerm_eq lift U S he]

theorem modelBox_restriction (lift : G → X) (hLift : ∀ g, (lift g).val.1 = project g)
    (g : G) : lift g ∈ modelBox X ↔ project g ∈ integralBox := by
  change (lift g).val.1 ∈ integralBox ↔ _
  rw [hLift]

/-- One compact open gives a compactly supported locally constant function
    whose group restriction fails the explicit torus test for every character.
    The model, its monic equations, closedness, and the lift are inputs. -/
theorem finiteModelWitness (hX : IsClosed X) (h : MonicCoordinates X)
    (lift : G → X) (hLift : ∀ g, (lift g).val.1 = project g) :
    ∃ U : Set X, IsCompact U ∧ IsClopen U ∧
      (∀ g, lift g ∈ U ↔ project g ∈ integralBox) ∧
      HasCompactSupport (U.indicator (fun _ => (1 : ℂ))) ∧
      (∀ x : X, ∀ᶠ y in 𝓝 x, U.indicator (fun _ => (1 : ℂ)) y =
        U.indicator (fun _ => (1 : ℂ)) x) ∧
      ∀ χ : Character, ¬ GroupPasses (U.indicator (fun _ => (1 : ℂ)) ∘ lift) χ := by
  let he := modelBox_restriction lift hLift
  let hc := modelBox_compact hX h
  let ho := modelBox_clopen X
  refine ⟨modelBox X, hc, ho, he, ?_, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact hc
    intro x hx
    exact Classical.byContradiction fun hnot => hx (Set.indicator_of_notMem hnot _)
  · intro x
    by_cases hx : x ∈ modelBox X
    · have hn : ∀ᶠ y in 𝓝 x, y ∈ modelBox X := ho.2.mem_nhds hx
      exact hn.mono fun y hy =>
        (Set.indicator_of_mem hy _).trans (Set.indicator_of_mem hx (fun _ => (1 : ℂ))).symm
    · have hn : ∀ᶠ y in 𝓝 x, y ∉ modelBox X := ho.1.isOpen_compl.mem_nhds hx
      exact hn.mono fun y hy =>
        (Set.indicator_of_notMem hy _).trans (Set.indicator_of_notMem hx _).symm
  · exact fun χ hpass => fails χ ((groupPasses_iff lift _ _ he χ).mp hpass)

end BKN.Five
#print axioms BKN.Five.monicRootBound
#print axioms BKN.Five.modelBox_compact
#print axioms BKN.Five.modelBox_clopen
#print axioms BKN.Five.finiteModelWitness
