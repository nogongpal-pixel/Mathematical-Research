module

public import MirrorPeriods.MomentsExtra.Poisson
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Stieltjes inversion on compact subintervals of the open moment interval
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Moments

open Finset PowerSeries Filter
open scoped Topology
open MeasureTheory
open scoped Real


def pArc (ε u x : ℝ) := Real.arctan ((u-x)/ε)

variable {a b x u ε : ℝ}

theorem pArc_deriv (he : 0 < ε) (u x : ℝ) :
    HasDerivAt (fun v => pArc ε v x) (pKernel ε u x) u := by
  convert! (((hasDerivAt_id' u).sub_const x).div_const ε).arctan using 1
  unfold pKernel
  field_simp
  ring

theorem pArc_integral (he : 0 < ε) (hab : a < b) (x : ℝ) :
    (∫ u in Set.Ioc a b, pKernel ε u x) = pArc ε b x - pArc ε a x := by
  have hc : Continuous (fun v => pKernel ε v x) := by
    unfold pKernel; fun_prop (disch := intro _; positivity)
  rw [← intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => pArc_deriv he u x)
      (hc.intervalIntegrable _ _)]

theorem pArc_bound (ε u x : ℝ) : ‖pArc ε u x‖ ≤ π/2 := by
  rw [pArc, Real.norm_eq_abs, abs_le]
  exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩

theorem pArc_right (hx : x < u) :
    Tendsto (fun ε => pArc ε u x) (𝓝[>] (0:ℝ)) (𝓝 (π/2)) := by
  simp only [pArc, div_eq_mul_inv (u-x)]
  exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    (tendsto_inv_nhdsGT_zero.const_mul_atTop (sub_pos.mpr hx))

theorem pArc_left (hx : u < x) :
    Tendsto (fun ε => pArc ε u x) (𝓝[>] (0:ℝ)) (𝓝 (-(π/2))) := by
  simp only [pArc, div_eq_mul_inv (u-x)]
  exact (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
    (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (sub_neg.mpr hx))

theorem pArc_limit (hab : a < b) (ha : x ≠ a) (hb : x ≠ b) :
    Tendsto (fun ε => pArc ε b x - pArc ε a x) (𝓝[>] (0:ℝ))
      (𝓝 ((Set.Ioc a b).indicator (fun _ => π) x)) := by
  rcases ha.lt_or_gt with h | h
  · rw [Set.indicator_of_notMem (fun he => h.not_ge he.1.le)]
    simpa only [sub_self] using (pArc_right (h.trans hab)).sub (pArc_right h)
  rcases hb.lt_or_gt with h' | h'
  · rw [Set.indicator_of_mem (show x ∈ Set.Ioc a b from ⟨h, h'.le⟩)]
    simpa only [sub_neg_eq_add, add_halves] using (pArc_right h').sub (pArc_left h)
  rw [Set.indicator_of_notMem (fun he => h'.not_ge he.2)]
  simpa only [sub_self] using (pArc_left h').sub (pArc_left h)

theorem pArc_mass {μ : Measure ℝ} [IsFiniteMeasure μ] (hab : a < b)
    (ha : μ {a} = 0) (hb : μ {b} = 0) :
    Tendsto (fun ε => ∫ x, pArc ε b x - pArc ε a x ∂μ) (𝓝[>] (0:ℝ))
      (𝓝 (μ.real (Set.Ioc a b) * π)) := by
  rw [← smul_eq_mul, ← integral_indicator_const π measurableSet_Ioc]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => π) ?_ ?_
    (integrable_const _) ?_
  · refine Eventually.of_forall (fun ε => Continuous.aestronglyMeasurable ?_)
    unfold pArc
    fun_prop
  · refine Eventually.of_forall (fun ε => ae_of_all _ (fun x => ?_))
    exact (norm_sub_le _ _).trans ((add_le_add (pArc_bound ε b x)
      (pArc_bound ε a x)).trans_eq (add_halves π))
  have h₁ : ∀ᵐ x ∂μ, x ≠ a := by simpa [ae_iff] using ha
  have h₂ : ∀ᵐ x ∂μ, x ≠ b := by simpa [ae_iff] using hb
  filter_upwards [h₁,h₂] with x hx hy
  exact pArc_limit hab hx hy

theorem pKernel_fubini (μ : Measure ℝ) [IsFiniteMeasure μ] (he : 0 < ε) (hab : a < b) :
    (∫ u in Set.Ioc a b, ∫ x, pKernel ε u x ∂μ) = ∫ x, pArc ε b x - pArc ε a x ∂μ := by
  have hc : Continuous (Function.uncurry (pKernel ε)) := by
    unfold pKernel Function.uncurry
    fun_prop (disch := intro _; positivity)
  have hi : Integrable (Function.uncurry (pKernel ε))
      ((volume.restrict (Set.Ioc a b)).prod μ) := by
    exact (integrable_const _).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun p => pKernel_bound he p.1 p.2)
  rw [integral_integral_swap hi]
  simp only [pArc_integral he hab]

variable {s : List ℝ} {τ : ℝ} {ν : ProbabilityMeasure U}

/-- Stieltjes inversion by bounded convergence on both sides of Fubini. -/
theorem UnitParams.inversion (hs : UnitParams s) (hr : Represents (powerMap s τ) ν)
    (ha : a ∈ V) (hb : b ∈ V) (hab : a < b) :
    (onReal ν).real (Set.Ioc a b) = ∫ u in Set.Ioc a b, etaDensity s τ u := by
  have h₁ := hs.poisson_interval_limit τ ha hb
  have h₂ := pArc_mass hab (hs.no_atom hr ha) (hs.no_atom hr hb)
  have he : (∫ u in Set.Ioc a b, (boundaryQ s τ u).im) =
      (onReal ν).real (Set.Ioc a b) * π := by
    refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    simp only [hs.poisson hr hε, pKernel_fubini (onReal ν) hε hab]
  simp only [etaDensity, integral_div, he, mul_div_cancel_right₀ _ Real.pi_pos.ne']

theorem ext_V {μ ξ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ V) (hξ : ∀ᵐ x ∂ξ, x ∈ V)
    (h : ∀ a ∈ V, ∀ b ∈ V, a < b → μ (Set.Ioc a b) = ξ (Set.Ioc a b)) :
    μ = ξ := by
  have hV : MeasurableSet V := measurableSet_Ioo
  have he : μ.comap (Subtype.val : V → ℝ) = ξ.comap (Subtype.val : V → ℝ) := by
    apply Measure.ext_of_Ioc'
    · intro a b hab
      rw [comap_subtype_coe_apply hV]
      exact measure_ne_top _ _
    intro a b hab
    rw [comap_subtype_coe_apply hV, comap_subtype_coe_apply hV, Set.image_subtype_val_Ioc]
    exact h _ a.2 _ b.2 hab
  rw [← Measure.restrict_eq_self_of_ae_mem hμ, ← map_comap_subtype_coe hV, he,
    map_comap_subtype_coe hV, Measure.restrict_eq_self_of_ae_mem hξ]

end MirrorPeriods.Moments
