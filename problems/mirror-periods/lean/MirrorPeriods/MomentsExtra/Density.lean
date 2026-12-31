module

public import MirrorPeriods.MomentsExtra.Inversion

/-!
# Density formula for all positive admissible powers
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Moments

open Finset PowerSeries Filter
open scoped Topology
open MeasureTheory
open scoped Real ENNReal


def etaMeasure (s : List ℝ) (τ : ℝ) : Measure ℝ :=
  (volume.restrict V).withDensity (fun u => ENNReal.ofReal (etaDensity s τ u))

variable {s : List ℝ} {τ : ℝ} {ν : ProbabilityMeasure U}

theorem UnitParams.eta_eq (hs : UnitParams s) (hτ : τ ∈ Set.Ioc (0:ℝ) 1)
    (hr : Represents (powerMap s τ) ν) : onReal ν = etaMeasure s τ := by
  have hv : ∀ᵐ x ∂etaMeasure s τ, x ∈ V :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)
  refine ext_V (hs.onReal_inside hr hτ.1) hv ?_
  intro a ha b hb hab
  have hsub : Set.Icc a b ⊆ V := fun _ hx => ⟨ha.1.trans_le hx.1, hx.2.trans_lt hb.2⟩
  have hi : IntegrableOn (etaDensity s τ) (Set.Ioc a b) :=
    ((hs.eta_cont τ).mono hsub).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hp : 0 ≤ᵐ[volume.restrict (Set.Ioc a b)] etaDensity s τ :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hu =>
      (hs.eta_pos hτ (hsub (Set.Ioc_subset_Icc_self hu))).le
  rw [etaMeasure, withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict_of_subset (Set.Ioc_subset_Icc_self.trans hsub),
    ← ofReal_integral_eq_lintegral_ofReal hi hp, ← hs.inversion hr ha hb hab]
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

theorem UnitParams.eta_represents (hs : UnitParams s) (hτ : τ ∈ Set.Ioc (0:ℝ) 1) :
    ∃ ν : ProbabilityMeasure U, Represents (powerMap s τ) ν ∧ onReal ν = etaMeasure s τ := by
  obtain ⟨ν, hr, _⟩ := hs.representation ⟨hτ.1.le, hτ.2⟩
  exact ⟨ν, hr, hs.eta_eq hτ hr⟩

theorem UnitParams.eta_probability (hs : UnitParams s) (hτ : τ ∈ Set.Ioc (0:ℝ) 1) :
    IsProbabilityMeasure (etaMeasure s τ) := by
  obtain ⟨ν, _, he⟩ := hs.eta_represents hτ
  rw [← he]
  infer_instance

theorem eta_ac (s : List ℝ) (τ : ℝ) : etaMeasure s τ ≪ volume :=
  (withDensity_absolutelyContinuous _ _).trans
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

theorem UnitParams.eta_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hs : UnitParams s) (hτ : τ ∈ Set.Ioc (0:ℝ) 1) (f : ℝ → E) :
    (∫ x, f x ∂etaMeasure s τ) = ∫ u in V, etaDensity s τ u • f u := by
  have hm : AEMeasurable (etaDensity s τ) (volume.restrict V) :=
    ((hs.eta_cont τ).aestronglyMeasurable measurableSet_Ioo).aemeasurable
  rw [etaMeasure, integral_withDensity_eq_integral_toReal_smul₀ hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  simp only [ENNReal.toReal_ofReal (hs.eta_pos hτ hu).le]

theorem UnitParams.mass_one (hs : UnitParams s) (hτ : τ ∈ Set.Ioc (0:ℝ) 1) :
    (∫ u in V, etaDensity s τ u) = 1 := by
  have := hs.eta_probability hτ
  simpa using (hs.eta_integral hτ (fun _ => (1:ℝ))).symm

theorem UnitParams.eta_integrable (hs : UnitParams s) (hτ : τ ∈ Set.Ioc (0:ℝ) 1) :
    IntegrableOn (etaDensity s τ) V := by
  by_contra hn
  exact one_ne_zero ((hs.mass_one hτ).symm.trans (integral_undef hn))

theorem UnitParams.eta_push {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hs : UnitParams s) (hτ : τ ∈ Set.Ioc (0:ℝ) 1) (hr : Represents (powerMap s τ) ν)
    (f : ℝ → E) : (∫ x : U, f x ∂ν) = ∫ u in V, etaDensity s τ u • f u := by
  rw [← hs.eta_integral hτ, ← hs.eta_eq hτ hr, onReal,
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).integral_map]

theorem UnitParams.eta_coeff (hs : UnitParams s) (hτ : τ ∈ Set.Ioc (0:ℝ) 1) (m : ℕ) :
    coeff m (powerMap s τ) = ∫ u in V, etaDensity s τ u * u^m := by
  obtain ⟨ν, hr, _⟩ := hs.eta_represents hτ
  exact (hr m).trans (hs.eta_push hτ hr (fun u => u^m))

theorem UnitParams.eta_power (hs : UnitParams s) (hτ : τ ∈ Set.Ioc (0:ℝ) 1)
    {z : ℂ} (hz : z ∈ slit) :
    powerFn s τ z = ∫ u in V, (etaDensity s τ u:ℂ) * resolv z u := by
  obtain ⟨ν, hr, _⟩ := hs.eta_represents hτ
  rw [hs.power_integral hr hz, hs.eta_push hτ hr (resolv z)]
  simp only [Complex.real_smul]

end MirrorPeriods.Moments
