module

public import MirrorPeriods.SunsetExtra.AmbientIntegrate
public import MirrorPeriods.SunsetExtra.AmbientPrimary
public import Mathlib.Analysis.Convex.PathConnected

/-!
# Regular ambient periods and their analytic continuation at the primary threshold
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open Finset MeasureTheory Filter
open scoped Topology


variable {n j : ℕ} {z : ℂ}

theorem ambient_source_iff : z ∈ sourceDomain ↔ z.re < 1 ∨ z.im ≠ 0 := by
  simp [sourceDomain, Complex.mem_slitPlane_iff, sub_pos]

theorem ambient_source_star {x : ℝ} (hx : x < 1) : StarConvex ℝ (x:ℂ) sourceDomain := by
  intro z hz a b ha hb he
  rw [ambient_source_iff] at hz ⊢
  simp only [Complex.real_smul, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero,
    zero_add, add_zero]
  by_cases h : b = 0
  · simp [h] at he
    simp [h, he, hx]
  rcases hz with hr | hi
  · left
    have hx' := mul_le_mul_of_nonneg_left hx.le ha
    have hr' := mul_lt_mul_of_pos_left hr (lt_of_le_of_ne hb (Ne.symm h))
    linarith
  exact Or.inr (mul_ne_zero h hi)

theorem ambient_jetPow_log (hz : 0 < z.re) (i : ℕ) :
    AnalyticAt ℂ (fun w => jetPow (Complex.log w) i) z := by
  have hl : AnalyticAt ℂ Complex.log z := by
    refine DifferentiableOn.analyticAt ?_ (Complex.isOpen_slitPlane.mem_nhds (.inl hz))
    exact fun _ hw => (Complex.hasDerivAt_log hw).differentiableAt.differentiableWithinAt
  exact (hl.pow i).div_const

theorem ambientTwist_analytic (hn : 4 ≤ n) (hj : j < n) (hz : 0 < z.re)
    (hs : z ∈ sourceDomain) : AnalyticAt ℂ (ambientTwist n j) z := by
  exact analyticAt_fun_sum _ fun i _ =>
    (ambient_jetPow_log hz i).mul (ambientExt_analytic hn ((Nat.sub_le j i).trans_lt hj) z hs)

theorem ambient_continue {F G : ℂ → ℂ}
    (hf : AnalyticAt ℂ F 1)
    (hg : ∀ w : ℂ, 0 < w.re → w ∈ sourceDomain → AnalyticAt ℂ G w)
    (he : ∀ w : ℂ, 0 < w.re → spread w < 1 → F w = G w) :
    F =ᶠ[𝓝[sourceDomain] (1:ℂ)] G := by
  have hk : (1:ℂ) ∈ kDomain := by simp [kDomain]
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hf.eventually_analyticAt (kDomain_open.mem_nhds hk))
  let s := Metric.ball (1:ℂ) r ∩ sourceDomain
  have h₁ : ∀ᶠ t : ℝ in 𝓝[<] 1, (t:ℂ) ∈ Metric.ball (1:ℂ) r := by
    have h := (Complex.continuous_ofReal.tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio 1))
    rw [Complex.ofReal_one] at h
    exact h.eventually (Metric.ball_mem_nhds _ hr)
  obtain ⟨t,ht,(ht' : t < 1)⟩ := (h₁.and self_mem_nhdsWithin).exists
  have ht₀ : (t:ℂ) ∈ s := ⟨ht, ambient_source_iff.mpr (.inl ht')⟩
  have hc : IsPreconnected s := (((convex_ball _ _).starConvex ht).inter
    (ambient_source_star ht')).isPathConnected ht₀ |>.isConnected.isPreconnected
  have hfa : AnalyticOnNhd ℂ F s := fun _ hw => (hb hw.1).1
  have hga : AnalyticOnNhd ℂ G s := fun _ hw => hg _ (hb hw.1).2 hw.2
  have ht₁ : (t:ℂ) ∈ smallDomain 1 := by
    have hp : 0 < t := (hb ht).2
    simpa [smallDomain, abs_of_pos hp]
  have hfg : F =ᶠ[𝓝 (t:ℂ)] G := by
    filter_upwards [kDomain_open.mem_nhds (hb ht).2,
      (smallDomain_open 1).mem_nhds ht₁] with z hz hz'
    exact he z hz (by simpa [ambientDomain] using smallDomain_subset 1 hz')
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr),
    self_mem_nhdsWithin] with w hw hw'
  exact hfa.eqOn_of_preconnected_of_eventuallyEq hga hc ht₀ hfg ⟨hw,hw'⟩

theorem ambientRegular_tip (hn : 4 ≤ n) (hj : j < n) :
    ∀ᶠ z in 𝓝[sourceDomain] (1:ℂ), ambientRegular n j z =
      ambientTwist n j z - (ambientLead n j:ℂ) * sourceB n z := by
  refine ambient_continue (G := fun z =>
    ambientTwist n j z - (ambientLead n j:ℂ) * sourceB n z)
    (ambientRegular_analytic (by omega) j) ?_ ?_
  · exact fun _ hw hs => (ambientTwist_analytic hn hj hw hs).sub
      (analyticAt_const.mul (ambient_sourceB_analytic hn _ hs))
  intro z hz hs
  have h : z ∈ ambientDomain 1 := by simpa [ambientDomain]
  rw [ambientRegular_eq (by omega) hj.le hz hs,
    ambientExt_zero hn (ambientDomain_slit Complex.one_re h)]

/-- The ambient coefficients and their continuation satisfy the full analytic
interface for descendant extraction, with explicit real leading constants. -/
theorem ambient_law (hn : 4 ≤ n) :
    AmbientLaw n (ambientCoeff n) (ambientExt n) (ambientLead n) := by
  refine ⟨fun _ hj => ambientCoeff_base hj.le, fun _ hj => ambientExt_analytic hn hj,
    fun _ hj _ hz => ambientExt_hasSum hn hj hz, fun _ hz => ambientExt_zero hn hz,
    ambientLead_zero n, ?_⟩
  intro j hj
  refine ⟨ambientRegular n j, ambientRegular_analytic (by omega) j, ?_⟩
  exact (ambientRegular_tip hn hj).filter_mono (nhdsWithin_mono _ wedge_sourceDomain)

end MirrorPeriods.Sunset