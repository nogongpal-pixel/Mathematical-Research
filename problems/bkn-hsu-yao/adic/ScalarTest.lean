/-
Model ID: GPT-6 (exact ID unavailable)
From absolute convergence for the complex matrix coefficient in (S1)
to absolute convergence before the compact-picture average.
-/
import Canonical
noncomputable section
namespace BKN.Five
open MeasureTheory Filter Topology
local instance : MeasurableSpace G := borel G
local instance : BorelSpace G := ⟨rfl⟩
attribute [local instance] groupLeft groupSFinite compactProbability groupSecondCountable
  groupT2 groupLocallyCompact

lemma raw_continuous (χ : Character) (X Y Z : ℂ) : Continuous (raw χ X Y Z) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  have h : IsOpen (cell g) := kOpen.preimage (continuous_const.mul continuous_id)
  have hg : g ∈ cell g := by change K (g⁻¹*g); rw [inv_mul_cancel]; exact kOne
  exact (continuousAt_const (y := raw χ X Y Z g)).congr_of_eventuallyEq
    ((h.eventually_mem hg).mono fun _ hk => const_cell (raw_right χ X Y Z) hk)

def positiveParam (χ : Character) (X : ℂ) : ℂ :=
  ↑‖valueAtFive χ‖ * ↑‖X‖ / valueAtFive χ

lemma positive_tendsto (χ : Character) :
    Tendsto (positiveParam χ) (𝓝[≠] 0) (𝓝[≠] 0) := by
  have ha := (central χ uniformizer).ne_zero
  change valueAtFive χ ≠ 0 at ha
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have h : Continuous (positiveParam χ) :=
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_norm)).div_const _
    have he : positiveParam χ 0 = 0 := by simp [positiveParam]
    simpa only [he] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  · filter_upwards [self_mem_nhdsWithin] with X hX
    change X ≠ 0 at hX
    change positiveParam χ X ≠ 0
    exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha))
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hX))) ha

lemma raw_positive (χ : Character) (X : ℂ) (Y Z : Circle) (g : G) :
    raw χ (positiveParam χ X) 1 1 g = (↑‖raw χ X Y Z g‖ : ℂ) := by
  have ha : valueAtFive χ ≠ 0 := (central χ uniformizer).ne_zero
  have h5 : ‖(5:ℂ)‖ = (5:ℝ) := by norm_num
  have ht : (↑‖testFn g‖ : ℂ) = testFn g := by
    by_cases h : project g ∈ integralBox <;> simp [testFn, Set.indicator, h]
  simp only [raw, spherical, positiveParam, norm_mul, norm_zpow, Circle.norm_coe, h5,
    one_zpow, mul_one, Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_ofNat, ht,
    div_zpow, mul_zpow]
  have e : valueAtFive χ ^ degree g * ((↑‖valueAtFive χ‖:ℂ) ^ degree g *
      (↑‖X‖:ℂ) ^ degree g / valueAtFive χ ^ degree g) =
      (↑‖valueAtFive χ‖:ℂ) ^ degree g * (↑‖X‖:ℂ) ^ degree g :=
    mul_div_cancel₀ _ (zpow_ne_zero _ ha) |>.trans rfl
  rw [← mul_assoc, mul_comm (valueAtFive χ ^ _ * _), mul_assoc]
  rw [mul_right_comm _ (testFn g) (_ / _), e]
  ac_rfl

def scalarIntegrand (f : G → ℂ) (χ : Character) (X Y Z : ℂ) (g : G) : ℂ :=
  (χ g : ℂ) * f g * ∫ k, pairAt χ X Y Z g k ∂compactHaar

lemma scalar_raw (χ : Character) (X Y Z : ℂ) (g : G) :
    scalarIntegrand testFn χ X Y Z g = ∫ k, raw χ X Y Z (k*g) ∂compactHaar := by
  rw [scalarIntegrand, ← integral_const_mul]
  exact integral_congr_ae (compactSupport.mono fun k hk => paired χ X Y Z g k hk)

lemma raw_integrable_compact (χ : Character) (X Y Z : ℂ) (g : G) :
    Integrable (fun k => raw χ X Y Z (k*g)) compactHaar := by
  haveI : IsFiniteMeasureOnCompacts groupHaar := by unfold groupHaar; infer_instance
  have h := (raw_continuous χ X Y Z).comp (continuous_id.mul (continuous_const (y := g)))
  exact h.continuousOn.integrableOn_compact kCompact


lemma norm_average (χ : Character) (X : ℂ) (Y Z : Circle) (g : G) :
    ‖scalarIntegrand testFn χ (positiveParam χ X) 1 1 g‖ =
      ∫ k, ‖raw χ X Y Z (k*g)‖ ∂compactHaar := by
  rw [scalar_raw]
  simp_rw [raw_positive χ X Y Z]
  rw [integral_complex_ofReal, Complex.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]

theorem absolute_of_scalar (χ : Character) (X : ℂ) (Y Z : Circle)
    (h : Integrable (scalarIntegrand testFn χ (positiveParam χ X) 1 1) groupHaar) :
    absolute groupHaar compactHaar testFn χ X Y Z := by
  have hc : Continuous (fun p : G × G => raw χ X Y Z (p.2 * p.1)) :=
    (raw_continuous χ X Y Z).comp (continuous_snd.mul continuous_fst)
  have hi : Integrable (fun p : G × G => raw χ X Y Z (p.2 * p.1))
      (groupHaar.prod compactHaar) :=
    (integrable_prod_iff hc.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun g => raw_integrable_compact χ X Y Z g,
       h.norm.congr (Eventually.of_forall (norm_average χ X Y Z))⟩
  exact hi.congr (((Measure.quasiMeasurePreserving_snd (μ := groupHaar)).ae compactSupport).mono fun p hp =>
    (paired χ X Y Z p.1 p.2 hp).symm)

/-- The (S1) and (S2) tests for a single compact-picture coefficient on the
central convergence ray. Integrability is required on G only. -/
def ScalarTest (f : G → ℂ) (χ : Character) : Prop :=
  ∃ (s : Finset Expo) (p : Expo → ℂ),
    ∀ Y Z : Circle, ∀ᶠ X : ℂ in 𝓝[≠] 0,
      Integrable (scalarIntegrand f χ X Y Z) groupHaar ∧
      (∫ g, scalarIntegrand f χ X Y Z g ∂groupHaar) * torusInverse χ X Y Z = laurent s p X Y Z

theorem scalarFails (χ : Character) : ¬ ScalarTest testFn χ := by
  rintro ⟨s,p,h⟩
  apply haarFails χ
  refine ⟨s,p,fun Y Z => ?_⟩
  have e := (positive_tendsto χ).eventually (h 1 1)
  filter_upwards [e, h Y Z] with X h₁ h₂
  exact ⟨absolute_of_scalar χ X Y Z h₁.1,h₂.2⟩
end BKN.Five
#print axioms BKN.Five.absolute_of_scalar
#print axioms BKN.Five.scalarFails
