module

public import MirrorPeriods.MomentsExtra.Margin
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Local Lipschitz regularity of the two beta-product densities
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Moments

open Finset PowerSeries Filter
open scoped Topology
open MeasureTheory
open scoped NNReal


private theorem midpoint_nonneg {h : ℝ → ℝ} (hc : Continuous h) (hl : h 0 = 0)
    (hr : h 1 = 0) (hm : ∀ x y, (h x + h y)/2 ≤ h ((x+y)/2))
    {a : ℝ} (ha : a ∈ U) : 0 ≤ h a := by
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, ha⟩ hc.continuousOn
  refine le_trans ?_ (hmin ha)
  rcases le_total (2*t) 1 with ht' | ht'
  · have hb := hm 0 (2*t)
    rw [hl, zero_add, zero_add, mul_div_cancel_left₀ _ (by norm_num)] at hb
    linarith only [hb, show h t ≤ h (2*t) from hmin (show 2*t ∈ U from ⟨mul_nonneg (by norm_num) ht.1, ht'⟩)]
  have hb := hm (2*t-1) 1
  rw [hr, add_zero, sub_add_cancel, mul_div_cancel_left₀ _ (by norm_num)] at hb
  linarith only [hb, show h t ≤ h (2*t-1) from hmin (show 2*t-1 ∈ U from
    ⟨sub_nonneg.mpr ht', by linarith only [ht.2]⟩)]

variable {g : ℝ → ℝ}

theorem Profile.log_concave (hg : Profile g) :
    ConcaveOn ℝ Set.univ (fun x => Real.log (g x)) := by
  have hmid (x y : ℝ) : (Real.log (g x) + Real.log (g y))/2 ≤
      Real.log (g ((x+y)/2)) := by
    have h := Real.log_le_log (mul_pos (hg.pos _) (hg.pos _)) (hg.mid x y)
    rw [Real.log_mul (hg.pos _).ne' (hg.pos _).ne', Real.log_pow] at h
    push_cast at h
    linarith
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  let p (t : ℝ) := t*x + (1-t)*y
  have hpcont : Continuous p := by
    unfold p
    fun_prop
  let h (t : ℝ) := Real.log (g (p t)) - (t*Real.log (g x) + (1-t)*Real.log (g y))
  have hc : Continuous h :=
    ((hg.cont.comp hpcont).log
      fun t => (hg.pos _).ne').sub (by fun_prop)
  have hm (t u : ℝ) : (h t + h u)/2 ≤ h ((t+u)/2) := by
    have hp : p ((t+u)/2) = (p t + p u)/2 := by
      unfold p
      ring
    unfold h
    rw [hp]
    linarith only [hmid (p t) (p u)]
  have hh := midpoint_nonneg hc (by simp [h, p]) (by simp [h, p]) hm
    (show a ∈ U from ⟨ha, by linarith⟩)
  simpa only [h, p, show 1-a = b by linarith, smul_eq_mul, sub_nonneg] using hh

theorem Profile.local (hg : Profile g) : LocallyLipschitz g := by
  have he : LocallyLipschitz Real.exp :=
    (Real.contDiff_exp (n := 1)).locallyLipschitz
  simpa only [Function.comp_def, Real.exp_log (hg.pos _)] using he.comp hg.log_concave.locallyLipschitz

def LipNear {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] (f : E → F) (x : E) :=
  ∃ K : ℝ≥0, ∃ t ∈ 𝓝 x, LipschitzOnWith K f t

variable {E F G : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] [PseudoMetricSpace G]
  {u : E} {f : E → F} {h : F → G} {k : E → G}

theorem LipNear.continuous (hf : LipNear f u) : ContinuousAt f u := by
  obtain ⟨K, t, ht, hk⟩ := hf
  exact hk.continuousOn.continuousAt ht

theorem LipNear.comp (hh : LipNear h (f u)) (hf : LipNear f u) : LipNear (h ∘ f) u := by
  obtain ⟨K, t, ht, hk⟩ := hh
  obtain ⟨L, s, hs, hl⟩ := hf
  have hp := hl.continuousOn.continuousAt hs
  exact ⟨_, _, inter_mem hs (hp.preimage_mem_nhds ht),
    hk.comp (hl.mono Set.inter_subset_left) (fun _ hx => hx.2)⟩

theorem LipNear.prod (hf : LipNear f u) (hk : LipNear k u) :
    LipNear (fun x => (f x, k x)) u := by
  obtain ⟨K, t, ht, hK⟩ := hf
  obtain ⟨L, s, hs, hL⟩ := hk
  exact ⟨_, _, inter_mem ht hs,
    (hK.mono Set.inter_subset_left).prodMk (hL.mono Set.inter_subset_right)⟩

theorem LipNear.mul {j l : ℝ → ℝ} {x : ℝ} (hj : LipNear j x) (hl : LipNear l x) :
    LipNear (fun v => j v * l v) x := by
  have hc : ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1 * p.2) := by fun_prop
  exact LipNear.comp (hc.locallyLipschitz _) (hj.prod hl)

def unlogistic (v : ℝ) := Real.log ((1-v)/v)
def baseDensity (g : ℝ → ℝ) (v : ℝ) := g (unlogistic v) * (1-v)⁻¹
def costDensity (g : ℝ → ℝ) (v : ℝ) := softplus (unlogistic v) * baseDensity g v

variable {v : ℝ}

theorem unlogistic_lip (hv : v ∈ V) : LipNear unlogistic v := by
  have hp := hv.1.ne'
  have hq := (sub_pos.mpr hv.2).ne'
  refine ContDiffAt.exists_lipschitzOnWith (𝕂 := ℝ) ?_
  unfold unlogistic
  fun_prop (disch := exact div_ne_zero hq hp)

theorem Profile.base_lip (hg : Profile g) (hv : v ∈ V) : LipNear (baseDensity g) v := by
  refine (LipNear.comp (hg.local _) (unlogistic_lip hv)).mul ?_
  refine ContDiffAt.exists_lipschitzOnWith (𝕂 := ℝ) ?_
  fun_prop (disch := exact (sub_pos.mpr hv.2).ne')

theorem Profile.cost_lip (hg : Profile g) (hv : v ∈ V) : LipNear (costDensity g) v := by
  have hc : ContDiff ℝ 1 softplus := by
    unfold softplus
    fun_prop (disch := exact fun x => (show 0 < 1 + Real.exp x by positivity).ne')
  exact (LipNear.comp (hc.locallyLipschitz _) (unlogistic_lip hv)).mul (hg.base_lip hv)

theorem Profile.base_pos (hg : Profile g) (hv : v ∈ V) : 0 < baseDensity g v :=
  mul_pos (hg.pos _) (inv_pos.mpr (sub_pos.mpr hv.2))

theorem Profile.base_meas (hg : Profile g) : Measurable (baseDensity g) := by
  have hm := hg.cont.measurable
  unfold baseDensity unlogistic
  fun_prop

theorem Profile.cost_meas (hg : Profile g) : Measurable (costDensity g) := by
  have hm := hg.base_meas
  unfold costDensity unlogistic
  fun_prop

@[simp] theorem unlogistic_logistic (x : ℝ) : unlogistic (logistic x) = x := by
  have he : (1-logistic x)/logistic x = Real.exp x := by
    unfold logistic
    field_simp
    ring
  rw [unlogistic, he, Real.log_exp]

theorem logistic_unlogistic (hv : v ∈ V) : logistic (unlogistic v) = v := by
  have hp := hv.1
  rw [logistic, unlogistic, Real.exp_log (div_pos (sub_pos.mpr hv.2) hp)]
  field_simp
  ring

end MirrorPeriods.Moments
