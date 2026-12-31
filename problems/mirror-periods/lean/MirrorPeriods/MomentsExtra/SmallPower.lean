module

public import MirrorPeriods.MomentsExtra.Density
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Differentiation of the density as the power decreases to zero
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Moments

open Finset PowerSeries Filter
open scoped Topology
open MeasureTheory
open scoped Real


def shiftDensity (s : List ℝ) (τ u : ℝ) := etaDensity s τ u * u / τ

variable {s : List ℝ} {τ u : ℝ}

theorem UnitParams.shift_eq (hs : UnitParams s) (hτ : 0 < τ) (hu : u ∈ V) :
    shiftDensity s τ u =
      Real.exp (τ * (boundaryH s u).re) * rho s u * Real.sinc (π*τ*rho s u) := by
  have hr := (hs.rho_inside hu).1
  have hp := hu.1
  have hπ := Real.pi_pos
  rw [shiftDensity, eta_formula, Real.sinc_of_ne_zero (by positivity)]
  field_simp

theorem UnitParams.shift_limit (hs : UnitParams s) (hu : u ∈ V) :
    Tendsto (fun τ => shiftDensity s τ u) (𝓝[>] (0:ℝ)) (𝓝 (rho s u)) := by
  let F (t : ℝ) := Real.exp (t * (boundaryH s u).re) * rho s u * Real.sinc (π*t*rho s u)
  have hc : Continuous F := by unfold F; fun_prop
  have he : F 0 = rho s u := by simp [F]
  have ht : Tendsto F (𝓝[>] 0) (𝓝 (rho s u)) := he ▸ hc.continuousWithinAt
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t h
  exact (hs.shift_eq h hu).symm

theorem half_admissible : (1:ℝ)/2 ∈ Set.Ioc (0:ℝ) 1 := by
  norm_num

theorem UnitParams.half_lower (hs : UnitParams s) (hu : u ∈ V) :
    Real.exp (1/2 * (boundaryH s u).re) * rho s u ≤ π * etaDensity s (1/2) u := by
  have hp := hu.1
  have hπ := Real.pi_pos
  have hr := hs.rho_inside hu
  have hsin : rho s u ≤ Real.sin (π*(1/2)*rho s u) := by
    have hi : π*(1/2)*rho s u ≤ π/2 := by
      rw [← mul_one_div π 2]
      exact mul_le_of_le_one_right (by positivity) hr.2.le
    have hlo : 0 ≤ π*(1/2)*rho s u := mul_nonneg (by positivity) hr.1.le
    refine le_trans ?_ (Real.mul_le_sin hlo hi)
    exact le_of_eq (by field_simp)
  refine le_trans ?_ (mul_le_of_le_one_right
    (mul_nonneg hπ.le (hs.eta_pos half_admissible hu).le) hu.2.le)
  rw [eta_formula]
  field_simp
  rwa [show rho s u * π / 2 = π*(1/2)*rho s u by ring]

def shiftBound (s : List ℝ) (u : ℝ) := 1 + π * etaDensity s (1/2) u

theorem UnitParams.shift_bound (hs : UnitParams s) (hτ : τ ∈ Set.Ioc (0:ℝ) (1/2)) (hu : u ∈ V) :
    ‖shiftDensity s τ u‖ ≤ shiftBound s u := by
  have ht : τ ∈ Set.Ioc (0:ℝ) 1 := ⟨hτ.1, hτ.2.trans half_admissible.2⟩
  have hp : 0 < shiftDensity s τ u := div_pos (mul_pos (hs.eta_pos ht hu) hu.1) ht.1
  have hr := hs.rho_inside hu
  rw [Real.norm_of_nonneg hp.le, hs.shift_eq hτ.1 hu, shiftBound]
  refine (mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le hr.1.le)
    (Real.sinc_le_one _)).trans ?_
  rcases le_total (boundaryH s u).re 0 with h | h
  · refine le_trans ?_ (le_add_of_nonneg_right
      (mul_nonneg Real.pi_pos.le (hs.eta_pos half_admissible hu).le))
    exact (mul_le_of_le_one_right (Real.exp_pos _).le hr.2.le).trans
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht.1.le h))
  refine le_trans ?_ ((hs.half_lower hu).trans (le_add_of_nonneg_left zero_le_one))
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hτ.2 h)) hr.1.le

theorem UnitParams.shift_integrable (hs : UnitParams s) : IntegrableOn (shiftBound s) V :=
  (integrableOn_const (by simp [V])).add ((hs.eta_integrable half_admissible).const_mul π)

theorem UnitParams.rho_integrable (hs : UnitParams s) : IntegrableOn (rho s) V := by
  refine (integrableOn_const (C := (1:ℝ)) (by simp [V])).mono'
    (hs.rho_cont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hr := hs.rho_inside hu
  exact (Real.norm_of_nonneg hr.1.le).trans_le hr.2.le

theorem tendsto_power_zero (s : List ℝ) (z : ℂ) :
    Tendsto (fun τ : ℝ => (powerFn s τ z - 1) / (τ:ℂ))
      (𝓝[>] 0) (𝓝 (logFn s z)) := by
  have hd := ((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const (logFn s z)).cexp
  have ht := hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)
  simpa [powerFn, Complex.real_smul, div_eq_mul_inv, mul_comm] using ht

/-- A globally bounded coordinate for the Stieltjes lemmas, equal to u on the
effective domain of integration. -/
def clip (u : ℝ) := min (max u 0) 1

theorem clip_axis : Axis clip := by
  refine ⟨by unfold clip; fun_prop, fun u => ?_⟩
  exact ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

theorem clip_eq (hu : u ∈ V) : clip u = u := by
  rw [clip, max_eq_left hu.1.le, min_eq_left hu.2.le]

def Vtransform (f : ℝ → ℝ) := stieltjes (volume.restrict V) clip f

theorem Vtransform_eq (f : ℝ → ℝ) (z : ℂ) :
    Vtransform f z = ∫ u in V, (f u:ℂ) * resolv z u := by
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  simp only [clip_eq hu]

theorem Vtransform_coeff {f : ℝ → ℝ} (hf : IntegrableOn f V) (m : ℕ) :
    coeff m (taylorPS (Vtransform f)) = ((∫ u in V, f u * u^m : ℝ) : ℂ) := by
  rw [Vtransform, clip_axis.taylor_coeff hf]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  simp only [clip_eq hu]

end MirrorPeriods.Moments
