module

public import MirrorPeriods.MomentsExtra.Cut

/-!
# Poisson kernel representation and absence of atoms
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Moments

open Finset PowerSeries Filter
open scoped Topology
open MeasureTheory
open scoped Real


def onReal (ν : ProbabilityMeasure U) : Measure ℝ :=
  Measure.map (fun x : U => (x:ℝ)) (ν:Measure U)

instance onReal_prob (ν : ProbabilityMeasure U) : IsProbabilityMeasure (onReal ν) :=
  ⟨by rw [onReal, Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

def pKernel (ε u x : ℝ) := ε / ((u-x)^2 + ε^2)

variable {s : List ℝ} {τ u x ε : ℝ} {ν : ProbabilityMeasure U}

theorem UnitParams.onReal_inside (hs : UnitParams s) (hr : Represents (powerMap s τ) ν)
    (hτ : 0 < τ) : ∀ᵐ x ∂onReal ν, x ∈ V := by
  exact (ae_map_iff measurable_subtype_coe.aemeasurable measurableSet_Ioo).mpr
    (hs.interior hr hτ)

theorem pKernel_eq (ε u x : ℝ) : pKernel ε u x = ((below u ε - x)⁻¹).im := by
  simp [pKernel, Complex.inv_im, Complex.normSq_apply, below, sq]

theorem pKernel_pos (he : 0 < ε) (u x : ℝ) : 0 < pKernel ε u x := by
  unfold pKernel
  positivity

theorem pKernel_self (ε : ℝ) (u : ℝ) : pKernel ε u u = ε⁻¹ := by
  simp [pKernel, sq]

theorem pKernel_bound (he : 0 < ε) (u x : ℝ) : ‖pKernel ε u x‖ ≤ ε⁻¹ := by
  rw [Real.norm_of_nonneg (pKernel_pos he u x).le, ← pKernel_self ε u, pKernel, pKernel]
  exact div_le_div_of_nonneg_left he.le (by positivity) (by simp [sq_nonneg])

theorem pKernel_cont (he : 0 < ε) (u : ℝ) : Continuous (pKernel ε u) := by
  unfold pKernel
  fun_prop (disch := intro x; positivity)

theorem int_pKernel (μ : Measure ℝ) [IsFiniteMeasure μ] (he : 0 < ε) (u : ℝ) :
    Integrable (pKernel ε u) μ :=
  (integrable_const _).mono' (pKernel_cont he u).aestronglyMeasurable
    (ae_of_all _ <| pKernel_bound he u)

theorem UnitParams.q_kernel (hs : UnitParams s) (hr : Represents (powerMap s τ) ν)
    {t : ℂ} (ht : t.im < 0) :
    boundaryQ s τ t = ∫ x, (t - (x:ℂ))⁻¹ ∂onReal ν := by
  rw [hs.boundaryQ_eq τ ht, qFn, hs.power_integral hr (Or.inr (inv_im_pos ht).ne'),
    ← integral_const_mul, onReal, integral_map measurable_subtype_coe.aemeasurable
      (kernel_cont ht).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [resolv, ← mul_inv, mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ (lower_ne_zero ht), one_mul]

theorem UnitParams.poisson (hs : UnitParams s) (hr : Represents (powerMap s τ) ν)
    (he : 0 < ε) (u : ℝ) : (boundaryQ s τ (below u ε)).im = ∫ x, pKernel ε u x ∂onReal ν := by
  have ht : (below u ε).im < 0 := (below_im u ε).trans_lt (neg_neg_of_pos he)
  have hi : Integrable (fun x : ℝ => (below u ε - (x:ℂ))⁻¹) (onReal ν) :=
    (integrable_const _).mono' (kernel_cont ht).aestronglyMeasurable
      (ae_of_all _ <| norm_kernel_bound ht)
  simp only [hs.q_kernel hr ht, im_integral hi, pKernel_eq]

theorem UnitParams.no_atom (hs : UnitParams s) (hr : Represents (powerMap s τ) ν)
    (hu : u ∈ V) : onReal ν {u} = 0 := by
  have hl : Tendsto (fun ε => (boundaryQ s τ (below u ε)).im * ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have ht := (Complex.continuous_im.continuousAt.comp
      (hs.boundaryQ_cont τ hu)).tendsto.comp (tendsto_below u)
    simpa only [Function.comp_def, mul_zero, id_eq] using ht.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
  rw [← measureReal_eq_zero_iff]
  refine le_antisymm (ge_of_tendsto hl ?_) measureReal_nonneg
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  rw [hs.poisson hr hε]
  have hb := setIntegral_le_integral (s := {u}) (int_pKernel (onReal ν) hε u)
    (ae_of_all _ fun x => (pKernel_pos hε u x).le)
  rw [integral_singleton, pKernel_self, smul_eq_mul, ← div_eq_mul_inv,
    div_le_iff₀ hε] at hb
  exact hb

def extensionIm (s : List ℝ) (τ : ℝ) (p : ℝ × ℝ) := (boundaryQ s τ (below p.1 p.2)).im

theorem UnitParams.extensionIm_cont (hs : UnitParams s) (τ : ℝ) {p : ℝ × ℝ}
    (hu : p.1 ∈ V) (he : 0 ≤ p.2) :
    ContinuousAt (extensionIm s τ) p := by
  have hb : Continuous (fun p : ℝ × ℝ => below p.1 p.2) := by unfold below; fun_prop
  refine Complex.continuous_im.continuousAt.comp
    (ContinuousAt.comp (g := boundaryQ s τ) ?_ (hb.continuousAt (x := p)))
  rcases he.eq_or_lt with he | he
  · rw [← he, below_zero]
    exact hs.boundaryQ_cont τ hu
  exact hs.boundaryQ_cont_lower τ ((below_im _ _).trans_lt (neg_neg_of_pos he))

theorem UnitParams.poisson_interval_limit (hs : UnitParams s) (τ : ℝ) {a b : ℝ}
    (ha : a ∈ V) (hb : b ∈ V) :
    Tendsto (fun ε => ∫ u in Set.Ioc a b, (boundaryQ s τ (below u ε)).im)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ u in Set.Ioc a b, (boundaryQ s τ u).im)) := by
  have hsub : Set.Icc a b ⊆ V := fun _ hx => ⟨ha.1.trans_le hx.1, hx.2.trans_lt hb.2⟩
  have hc : ContinuousOn (extensionIm s τ) (Set.Icc a b ×ˢ U) :=
    fun _ h => (hs.extensionIm_cont τ (hsub h.1) h.2.1).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
    (integrableOn_const (by simp)) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    intro u hu
    exact ((hs.extensionIm_cont τ (p := (u, ε)) (hsub (Set.Ioc_subset_Icc_self hu))
      (le_of_lt hε)).comp (f := fun v => (v, ε))
        (continuousAt_id.prodMk_nhds continuousAt_const)).continuousWithinAt
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds zero_lt_one)] with ε hε hε'
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact hC (u, ε) ⟨Set.Ioc_subset_Icc_self hu, le_of_lt hε, le_of_lt hε'⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact (Complex.continuous_im.continuousAt.comp
    (hs.boundaryQ_cont τ (hsub (Set.Ioc_subset_Icc_self hu)))).tendsto.comp (tendsto_below u)

end MirrorPeriods.Moments
