/-
Model ID: GPT-6 (exact ID unavailable)
From a group-level integral identity to the contradiction on the two rays.
The measure formula below is kept explicit as an external hypothesis.
-/
import Principal

noncomputable section
namespace BKN.Five
open MeasureTheory Filter Topology

def measureTerm (r : G → ℂ) (d : ℕ) (i : ℤ × ℤ) : ℂ :=
  (5:ℂ)^(2*(i.1+i.2)) * (∫ p, r (sample d i.1 i.2 p) ∂μ)

variable [MeasurableSpace G]

/-- An integration formula for arbitrary right K-invariant functions
supported where the central coordinate has norm at most one. -/
def Iwasawa (dg : Measure G) : Prop :=
  ∀ r : G → ℂ, Integrable r dg → (∀ g k, K k → r (g*k) = r g) →
    (∀ g : G, 1 < ‖(g.1:F)‖ → r g = 0) →
    ∃ b : ℕ → ℂ, (∀ d, HasSum (measureTerm r d) (b d)) ∧
      HasSum b (∫ g, r g ∂dg)

/-- A necessary condition involving just one pair of induced vectors.
The polynomial is fixed on the whole auxiliary unitary torus. -/
def ZetaCondition (dg dk : Measure G) (f : G → ℂ) (χ : Character) : Prop :=
  ∃ (s : Finset Expo) (p : Expo → ℂ),
    ∀ Y Z : Circle, ∀ᶠ X : ℂ in 𝓝[≠] 0,
      absolute dg dk f χ X Y Z ∧
      zeta dg dk f χ X Y Z * torusInverse χ X Y Z = laurent s p X Y Z

omit [MeasurableSpace G] in
lemma measureTerm_raw (χ : Character) (X Y Z : ℂ) (d : ℕ) (i : ℤ × ℤ) :
    measureTerm (raw χ X Y Z) d i = term integralBox χ Y Z d i * X^d := by
  have hs (p : F × F) : raw χ X Y Z (sample d i.1 i.2 p) =
      (χ (sample d i.1 i.2 p) : ℂ) * testFn (sample d i.1 i.2 p) *
        ((5:ℂ)^(-(i.1+i.2)) * X^d * Y^i.1 * Z^i.2) := by
    have he : (χ (sample d i.1 i.2 p) : ℂ) = valueAtFive χ ^ d := by
      simp only [sample, factors, map_pow]
      rfl
    simp only [he, raw, spherical, degree_sample, zpow_natCast]
    simp only [sample, exponent_triangular]
  have ht := congrFun (groupTerm_eq project integralBox integralBox (fun _ => Iff.rfl)
    χ Y Z d) i
  have hp : (5:ℂ)^(2*(i.1+i.2)) * (5:ℂ)^(-(i.1+i.2)) = (5:ℂ)^(i.1+i.2) := by
    rw [← zpow_add₀ (by norm_num : (5:ℂ) ≠ 0)]
    congr 1
    omega
  rw [← ht]
  unfold measureTerm groupTerm
  simp_rw [hs]
  rw [integral_mul_const, ← hp]
  change _ = (5:ℂ)^(2*(i.1+i.2)) * (5:ℂ)^(-(i.1+i.2)) *
    (∫ p, (χ (sample d i.1 i.2 p) : ℂ) * testFn (sample d i.1 i.2 p) ∂μ) *
    Y^i.1 * Z^i.2 * X^d
  ring

variable [MeasurableMul G] (dg dk : Measure G) [dg.IsMulLeftInvariant]
    [SFinite dg] [IsProbabilityMeasure dk]

theorem failsZeta (hi : Iwasawa dg) (hk : ∀ᵐ k ∂dk, K k)
    (χ : Character) : ¬ ZetaCondition dg dk testFn χ := by
  rintro ⟨s,p,h⟩
  apply circleFails χ
  refine ⟨s,p,fun Y Z => (h Y Z).mono ?_⟩
  rintro X ⟨ha,he⟩
  obtain ⟨h₁,h₂⟩ := unfoldZeta dg dk hk χ X Y Z ha
  obtain ⟨b,hb,hs⟩ := hi _ h₁ (raw_right χ X Y Z) (raw_zero χ X Y Z)
  refine ⟨_,_,signedSum χ Y Z,?_,he⟩
  rw [h₂]
  exact hs.congr_fun fun d =>
    HasSum.unique ((HasSum.mul_right (X^d) (signedSum χ Y Z d)).congr_fun
      (measureTerm_raw χ X Y Z d)) (hb d)

/-- A single compact open in the given model works for every character. -/
theorem groupWitness {ι : Type} (M : Set (Space × (ι → F))) (hM : IsClosed M)
    (hm : MonicCoordinates M) (lift : G → M) (hl : ∀ g, (lift g).val.1 = project g)
    (hi : Iwasawa dg) (hk : ∀ᵐ k ∂dk, K k) :
    ∃ U : Set M, IsCompact U ∧ IsClopen U ∧
        HasCompactSupport (U.indicator (fun _ => (1 : ℂ))) ∧
        (∀ x : M, ∀ᶠ y in 𝓝 x, U.indicator (fun _ => (1 : ℂ)) y =
          U.indicator (fun _ => (1 : ℂ)) x) ∧
        ∀ χ : Character, ¬ ZetaCondition dg dk (U.indicator (fun _ => (1 : ℂ)) ∘ lift) χ := by
  obtain ⟨U,hc,ho,hr,hs,hlc,_⟩ := finiteModelWitness hM hm lift hl
  have hu : U.indicator (fun _ => (1 : ℂ)) ∘ lift = testFn := by
    funext g
    unfold testFn
    rw [Function.comp_apply]
    by_cases hg : project g ∈ integralBox
    · rw [Set.indicator_of_mem ((hr g).mpr hg), Set.indicator_of_mem hg]
    · rw [Set.indicator_of_notMem (mt (hr g).mp hg), Set.indicator_of_notMem hg]
  exact ⟨U,hc,ho,hs,hlc,fun χ => by rw [hu]; exact failsZeta dg dk hi hk χ⟩

end BKN.Five
#print axioms BKN.Five.failsZeta
#print axioms BKN.Five.groupWitness
