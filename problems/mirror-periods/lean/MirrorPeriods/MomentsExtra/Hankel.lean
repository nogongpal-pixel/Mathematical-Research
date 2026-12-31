module

public import MirrorPeriods.MomentsExtra.Andreief

/-!
# Strict total positivity for every forward difference of the two coefficient sequences
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Moments

open Finset PowerSeries Filter
open scoped Topology
open MeasureTheory Matrix


def logShift (s : List ℝ) : PS := PowerSeries.mk (fun m => coeff (m+1) (logMap s))

@[simp] theorem logShift_coeff (s : List ℝ) (m : ℕ) :
    coeff m (logShift s) = coeff (m+1) (logMap s) :=
  coeff_mk _ _

theorem logShift_eq (s : List ℝ) : X * logShift s = logMap s := by
  ext m
  cases m with
  | zero => simp [coeff_zero_eq_constantCoeff_apply, logMap_zero]
  | succ m =>
  rw [coeff_succ_X_mul, logShift_coeff]

def diffWeight (g : ℝ → ℝ) (k : ℕ) (u : ℝ) := g u * (1-u)^k

variable {g : ℝ → ℝ} {p : PS} {n : ℕ} {e f : Fin n → ℕ}

theorem PositiveWeight.diff_pos (hg : PositiveWeight g) (k : ℕ) :
    PositiveWeight (diffWeight g k) := by
  have hc : Continuous (fun u : ℝ => (1-u)^k) := by fun_prop
  refine ⟨hg.int.mul_bdd (c := 1) hc.aestronglyMeasurable ?_,
    hg.cont.mul hc.continuousOn, fun u hu =>
      mul_pos (hg.pos _ hu) (pow_pos (sub_pos.mpr hu.2) _)⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [norm_pow, Real.norm_of_nonneg (sub_nonneg.mpr hu.2.le)]
  exact pow_le_one₀ (sub_nonneg.mpr hu.2.le) (sub_le_self _ hu.1.le)

theorem PositiveWeight.diff_int (hg : PositiveWeight g) (m k : ℕ) :
    IntegrableOn (fun u => diffWeight g k u * u^m) V :=
  (integrableOn_iff_comap_subtypeVal measurableSet_Ioo).mpr ((hg.diff_pos k).weightPow_int m)

theorem PositiveWeight.diff_eq (hg : PositiveWeight g)
    (hp : ∀ m, coeff m p = ∫ u in V, g u * u^m) (m k : ℕ) :
    diff p m k = ∫ u in V, diffWeight g k u * u^m := by
  induction k generalizing m with
  | zero => simpa [diff, diffWeight] using hp m
  | succ k ih =>
  rw [diff, ih, ih, ← integral_sub (hg.diff_int m k) (hg.diff_int (m+1) k)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [diffWeight, pow_succ]
  ring

def HankelStrict (p : PS) : Prop :=
  ∀ (k n : ℕ) (e f : Fin n → ℕ), StrictMono e → StrictMono f →
    0 < (Matrix.of (fun i j => diff p (e i + f j) k)).det

theorem PositiveWeight.hankel (hg : PositiveWeight g)
    (hp : ∀ m, coeff m p = ∫ u in V, g u * u^m) : HankelStrict p := by
  intro k n e f he hf
  simp only [hg.diff_eq hp]
  exact (hg.diff_pos k).det_pos e f he hf

variable {s : List ℝ} {τ : ℝ}

/-- All finite Hankel minors of the powered coefficients, after k differences. -/
theorem UnitParams.power_hankel (hs : UnitParams s) (hτ : τ ∈ Set.Ioc (0:ℝ) 1) :
    HankelStrict (powerMap s τ) := by
  have hg : PositiveWeight (etaDensity s τ) :=
    ⟨hs.eta_integrable hτ, hs.eta_cont τ, fun _ => hs.eta_pos hτ⟩
  exact hg.hankel (hs.eta_coeff hτ)

/-- The same conclusion for the coefficients of H(z)/z. -/
theorem UnitParams.log_hankel (hs : UnitParams s) : HankelStrict (logShift s) := by
  have hg : PositiveWeight (rho s) :=
    ⟨hs.rho_integrable, hs.rho_cont, fun _ hu => (hs.rho_inside hu).1⟩
  exact hg.hankel (fun m => (logShift_coeff s m).trans (hs.rho_coeff m))

end MirrorPeriods.Moments
