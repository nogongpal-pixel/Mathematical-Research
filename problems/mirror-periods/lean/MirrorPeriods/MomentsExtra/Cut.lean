module

public import MirrorPeriods.MomentsExtra.Boundary

/-!
# Limits from the upper half-plane and strict boundary phases
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Moments

open Finset PowerSeries Filter
open scoped Topology
open MeasureTheory
open scoped Real


def boundaryF (s : List ℝ) := extension (baseDensity (fullProfile s))
def boundaryM (s : List ℝ) := extension (costDensity (fullProfile s))
def boundaryH (s : List ℝ) (t : ℂ) := (listMean s : ℂ) - boundaryM s t / boundaryF s t
def boundaryQ (s : List ℝ) (τ : ℝ) (t : ℂ) := t⁻¹ * Complex.exp (τ * boundaryH s t)

def below (u ε : ℝ) : ℂ := u - (ε:ℂ)*Complex.I

variable {s : List ℝ} {t : ℂ} {u ε : ℝ}

@[simp] theorem below_zero (u : ℝ) : below u 0 = u := by
  simp [below]

@[simp] theorem below_im (u ε : ℝ) : (below u ε).im = -ε := by
  simp [below]

theorem tendsto_below (u : ℝ) : Tendsto (below u) (𝓝[>] 0) (𝓝 (u:ℂ)) := by
  have hc : Continuous (below u) := by unfold below; fun_prop
  simpa only [below_zero] using hc.continuousWithinAt (s := Set.Ioi 0) (x := 0) |>.tendsto

theorem lower_ne_zero (ht : t.im < 0) : t ≠ 0 :=
  fun he => ht.ne (by rw [he, Complex.zero_im])

theorem UnitParams.boundaryF_eq (hs : UnitParams s) (ht : t.im < 0) :
    boundaryF s t = cutPeriod s t := by
  rw [boundaryF, hs.base_weight.extension_eq ht, cutPeriod_integral _ (lower_ne_zero ht)]

theorem UnitParams.boundaryM_eq (hs : UnitParams s) (ht : t.im < 0) :
    boundaryM s t = cutCost s t := by
  rw [boundaryM, hs.cost_weight.extension_eq ht, cutCost_integral _ (lower_ne_zero ht)]

theorem UnitParams.boundaryH_eq (hs : UnitParams s) (ht : t.im < 0) :
    boundaryH s t = cutLog s t := by
  rw [boundaryH, hs.boundaryF_eq ht, hs.boundaryM_eq ht, cutLog_eq _ (lower_ne_zero ht)]

theorem UnitParams.boundaryQ_eq (hs : UnitParams s) (τ : ℝ) (ht : t.im < 0) :
    boundaryQ s τ t = qFn s τ t⁻¹ := by
  rw [boundaryQ, hs.boundaryH_eq ht, cutLog, qFn, powerFn]

theorem UnitParams.boundaryF_pos (hs : UnitParams s) (hu : u ∈ V) :
    0 < (boundaryF s u).im := by
  rw [boundaryF, extension_im _ hu]
  exact mul_pos (hs.law.base_pos hu) Real.pi_pos

theorem UnitParams.boundaryF_ne (hs : UnitParams s) (hu : u ∈ V) :
    boundaryF s u ≠ 0 :=
  fun he => (hs.boundaryF_pos hu).ne' (by rw [he, Complex.zero_im])

theorem UnitParams.boundaryH_cont (hs : UnitParams s) (hu : u ∈ V) :
    ContinuousAt (boundaryH s) (u:ℂ) := by
  exact continuousAt_const.sub ((hs.cost_weight.extension_cont hu).div
    (hs.base_weight.extension_cont hu) (hs.boundaryF_ne hu))

theorem UnitParams.boundaryQ_cont (hs : UnitParams s) (τ : ℝ) (hu : u ∈ V) :
    ContinuousAt (boundaryQ s τ) (u:ℂ) := by
  exact (continuousAt_id.inv₀ (Complex.ofReal_ne_zero.mpr hu.1.ne')).mul
    (continuousAt_const.mul (hs.boundaryH_cont hu)).cexp

theorem UnitParams.boundaryQ_cont_lower (hs : UnitParams s) (τ : ℝ) (ht : t.im < 0) :
    ContinuousAt (boundaryQ s τ) t := by
  have hc := (hs.q_analytic τ t⁻¹ (Or.inr (inv_im_pos ht).ne')).continuousAt.comp
    (continuousAt_id.inv₀ (lower_ne_zero ht))
  refine hc.congr_of_eventuallyEq ?_
  exact (Complex.continuous_im.continuousAt.eventually (gt_mem_nhds ht)).mono
    (fun _ h => hs.boundaryQ_eq τ h)

def marginFn (s : List ℝ) (t : ℂ) := (t - (boundaryF s t)⁻¹).im

theorem UnitParams.marginFn_pos (hs : UnitParams s) (hu : u ∈ V) :
    0 < marginFn s u := by
  rw [marginFn, Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.inv_im, ← neg_div, neg_neg]
  exact div_pos (hs.boundaryF_pos hu) (Complex.normSq_pos.mpr (hs.boundaryF_ne hu))

theorem UnitParams.boundaryH_phase (hs : UnitParams s) (hu : u ∈ V) :
    (boundaryH s u).im ∈ Set.Ioo (0:ℝ) π := by
  have hc : ContinuousAt (marginFn s) (u:ℂ) :=
    Complex.continuous_im.continuousAt.comp (continuousAt_id.sub
      ((hs.base_weight.extension_cont hu).inv₀ (hs.boundaryF_ne hu)))
  have hd : ContinuousAt (fun t => (boundaryH s t).im) (u:ℂ) :=
    Complex.continuous_im.continuousAt.comp (hs.boundaryH_cont hu)
  have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), marginFn s (below u ε) ≤ (boundaryH s (below u ε)).im ∧
      (boundaryH s (below u ε)).im ≤ π - marginFn s (below u ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have ht : (below u ε).im < 0 := (below_im u ε).trans_lt (neg_neg_of_pos hε)
    rw [marginFn, hs.boundaryF_eq ht, hs.boundaryH_eq ht]
    exact hs.cut_margin ht
  have h₁ := hc.tendsto.comp (tendsto_below u)
  have h₂ := hd.tendsto.comp (tendsto_below u)
  have ll := le_of_tendsto_of_tendsto h₁ h₂ (he.mono fun _ h => h.1)
  have rr := le_of_tendsto_of_tendsto h₂ (tendsto_const_nhds.sub h₁) (he.mono fun _ h => h.2)
  exact ⟨(hs.marginFn_pos hu).trans_le ll, rr.trans_lt (sub_lt_self _ (hs.marginFn_pos hu))⟩

/-- The upper boundary value at 1/u exists for unrestricted approach from above. -/
theorem UnitParams.log_boundary (hs : UnitParams s) (hu : u ∈ V) :
    Tendsto (logFn s) (𝓝[{z : ℂ | 0 < z.im}] (u:ℂ)⁻¹) (𝓝 (boundaryH s u)) := by
  have hi : Tendsto (fun z => z⁻¹) (𝓝[{z : ℂ | 0 < z.im}] (u:ℂ)⁻¹) (𝓝 (u:ℂ)) := by
    have hn : (u:ℂ)⁻¹ ≠ 0 := inv_ne_zero <| Complex.ofReal_ne_zero.mpr hu.1.ne'
    simpa using! (continuousAt_id.inv₀ hn).continuousWithinAt
      (s := {z : ℂ | 0 < z.im}) |>.tendsto
  refine ((hs.boundaryH_cont hu).tendsto.comp hi).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  change 0 < z.im at hz
  have hn : z ≠ 0 := fun he => hz.ne' (by rw [he, Complex.zero_im])
  have ht : z⁻¹.im < 0 := by
    rw [Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hz) (Complex.normSq_pos.mpr hn)
  rw [Function.comp_apply, hs.boundaryH_eq ht, cutLog, inv_inv]

def rho (s : List ℝ) (u : ℝ) := (boundaryH s u).im / π
def etaDensity (s : List ℝ) (τ u : ℝ) := (boundaryQ s τ u).im / π

theorem UnitParams.rho_inside (hs : UnitParams s) (hu : u ∈ V) : rho s u ∈ V := by
  have h := hs.boundaryH_phase hu
  exact ⟨div_pos h.1 Real.pi_pos, (div_lt_one Real.pi_pos).mpr h.2⟩

theorem UnitParams.rho_cont (hs : UnitParams s) : ContinuousOn (rho s) V := by
  intro u hu
  exact ((Complex.continuous_im.continuousAt.comp
    ((hs.boundaryH_cont hu).comp Complex.continuous_ofReal.continuousAt)).div_const π).continuousWithinAt

theorem UnitParams.eta_cont (hs : UnitParams s) (τ : ℝ) : ContinuousOn (etaDensity s τ) V := by
  intro u hu
  exact ((Complex.continuous_im.continuousAt.comp
    ((hs.boundaryQ_cont τ hu).comp Complex.continuous_ofReal.continuousAt)).div_const π).continuousWithinAt

theorem eta_formula (s : List ℝ) (τ u : ℝ) :
    etaDensity s τ u = Real.exp (τ * (boundaryH s u).re) / (π*u) * Real.sin (π*τ*rho s u) := by
  have hp : π*τ*rho s u = τ*(boundaryH s u).im := by
    rw [rho, mul_comm π, mul_assoc, mul_div_cancel₀ _ Real.pi_pos.ne']
  rw [etaDensity, boundaryQ, ← Complex.ofReal_inv, Complex.im_ofReal_mul, Complex.exp_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, hp]
  simp only [div_eq_mul_inv, mul_inv_rev]; ring

theorem UnitParams.eta_pos (hs : UnitParams s) {τ : ℝ} (hτ : τ ∈ Set.Ioc (0:ℝ) 1)
    (hu : u ∈ V) : 0 < etaDensity s τ u := by
  rw [eta_formula]
  have hr := hs.rho_inside hu
  refine mul_pos (div_pos (Real.exp_pos _) (mul_pos Real.pi_pos hu.1))
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos (mul_pos Real.pi_pos hτ.1) hr.1) ?_)
  rw [mul_assoc]
  exact mul_lt_of_lt_one_right Real.pi_pos (by simpa using
    (mul_lt_mul_of_pos_left hr.2 hτ.1).trans_le (by simpa using hτ.2))

end MirrorPeriods.Moments
