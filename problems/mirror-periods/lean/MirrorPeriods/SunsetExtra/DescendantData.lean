module

public import MirrorPeriods.SunsetExtra.InverseLimit
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Interface between the ambient series and the inverse mirror germ
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Finset

/-- The analytic facts about the ambient series used to pass to a local
descendant. The index order in the real array is degree, then power of h. -/
structure AmbientLaw (n : ℕ) (B : ℕ → ℕ → ℝ) (A : ℕ → ℂ → ℂ) (L : ℕ → ℝ) : Prop where
  base : ∀ j < n, B 0 j = if j = 0 then 1 else 0
  analytic : ∀ j < n, AnalyticOnNhd ℂ (A j) {z | 1-z ∈ Complex.slitPlane}
  series : ∀ j < n, ∀ z : ℂ, ‖z‖ < 1 →
    HasSum (fun m => (B m j:ℂ) * z^m) (A j z)
  primary : ∀ z : ℂ, 1-z ∈ Complex.slitPlane → A 0 z = sourceB n z
  L0 : L 0 = 1
  regular : ∀ j < n, ∃ f : ℂ → ℂ, AnalyticAt ℂ f 1 ∧
    ∀ᶠ z in 𝓝[wedge (99/100)] (1:ℂ),
      f z = (∑ i ∈ range (j+1), (Complex.log z)^i / (i.factorial:ℂ) * A (j-i) z) -
        (L j:ℂ) * sourceB n z

def sourceDomain : Set ℂ := {z | 1-z ∈ Complex.slitPlane}

variable {n j : ℕ} {B : ℕ → ℕ → ℝ} {A : ℕ → ℂ → ℂ} {L : ℕ → ℝ} {z : ℂ}

theorem sourceDomain_open : IsOpen sourceDomain := by
  exact Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)

theorem sourceDomain_zero : (0:ℂ) ∈ sourceDomain := by
  simp [sourceDomain]

theorem sourceDomain_iff (hn : 4 ≤ n) : z ∈ sourceDomain ↔ threshold n * z ∈ slit n := by
  simp [sourceDomain,slit,mul_right_comm (threshold n) z,threshold_mul hn,sub_eq_add_neg]

theorem wedge_sourceDomain : wedge (99/100) ⊆ sourceDomain := by
  intro z hz
  exact (sourceDomain_iff (n := 4) le_rfl).mpr (threshold_slit le_rfl (wedge_subset_cap le_rfl hz) (wedge_ne hz))

theorem ball_sourceDomain : Metric.ball (0:ℂ) 1 ⊆ sourceDomain := by
  exact ball_subset_closedExceptOne.trans ((closedExceptOne_subset (by norm_num)).trans wedge_sourceDomain)

theorem log_analytic_domain (hn : 4 ≤ n) : AnalyticOnNhd ℂ (sourceLog n) sourceDomain := by
  intro z hz
  have h : AnalyticAt ℂ (logAverage n) (threshold n * z) := by
    refine DifferentiableOn.analyticAt ?_ ((slit_open n).mem_nhds ((sourceDomain_iff hn).mp hz))
    exact fun _ hu => (logAverage_deriv hn hu).differentiableAt.differentiableWithinAt
  exact (h.comp (analyticAt_const.mul analyticAt_id)).neg

theorem AmbientLaw.at_zero (h : AmbientLaw n B A L) (hj : j < n) :
    A j 0 = if j = 0 then 1 else 0 := by
  have hs := h.series j hj 0 (by norm_num)
  have h₀ := hasSum_ite_eq 0 (B 0 j:ℂ)
  have he : A j 0 = (B 0 j:ℂ) := by
    apply hs.unique
    refine h₀.congr_fun fun m => ?_
    by_cases hm : m=0
    · simp [hm]
    simp [hm]
  rw [he,h.base j hj]
  split <;> simp

theorem AmbientLaw.taylor (h : AmbientLaw n B A L) (hj : j < n) (m : ℕ) :
    taylorCoeff (A j) m = (B m j:ℂ) := by
  have h₁ : HasFPowerSeriesAt (A j)
      (FormalMultilinearSeries.ofScalars ℂ fun i => (B i j:ℂ)) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
    rw [Metric.mem_ball,dist_zero_right] at hz
    simpa only [FormalMultilinearSeries.coeff_ofScalars,zero_add,smul_eq_mul,mul_comm] using h.series j hj z hz
  have h₂ : HasFPowerSeriesAt (A j) (taylorSeries (A j)) 0 :=
    (h.analytic j hj 0 sourceDomain_zero).hasFPowerSeriesAt
  rw [taylorCoeff,h₂.eq_formalMultilinearSeries h₁,FormalMultilinearSeries.coeff_ofScalars]

end MirrorPeriods.Sunset
