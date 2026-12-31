module

public import MirrorPeriods.SunsetExtra.AmbientDominated
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Positive-axis logarithmic moments with exponential damping
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open Finset MeasureTheory Filter
open scoped Topology
open scoped Real


def logSize (k : ℕ) (x : ℝ) := |Real.log x|^k / (k.factorial:ℝ)

def logMass (m k : ℕ) (δ x : ℝ) := x^m * logSize k x * Real.exp (-δ*x)

def powerMass (q δ x : ℝ) := x^q * Real.exp (-δ*x)

def logMajorant (m k : ℕ) (δ x : ℝ) :=
  (2:ℝ)^k * (powerMass (m+1/2) δ x + powerMass (m+(-1/2)) δ x)

variable {x δ q : ℝ}

theorem logSize_nonneg (k : ℕ) (x : ℝ) : 0 ≤ logSize k x := by
  unfold logSize
  positivity

theorem logMass_nonneg (m k : ℕ) (δ : ℝ) (hx : 0 ≤ x) : 0 ≤ logMass m k δ x :=
  mul_nonneg (mul_nonneg (pow_nonneg hx _) (logSize_nonneg _ _)) (Real.exp_pos _).le

theorem logSize_bound (k : ℕ) (hx : 0 < x) :
    logSize k x ≤ (2:ℝ)^k * (x^(1/2:ℝ) + x^(-1/2:ℝ)) := by
  have he : Real.exp (|Real.log x|/2) ≤ x^(1/2:ℝ) + x^(-1/2:ℝ) := by
    rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx]
    rcases le_total 0 (Real.log x) with h | h
    · rw [abs_of_nonneg h, mul_one_div]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    rw [abs_of_nonpos h, show Real.log x * (-1/2) = -Real.log x / 2 by ring]
    exact le_add_of_nonneg_left (Real.exp_pos _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((Real.pow_div_factorial_le_exp _ (by positivity) k).trans he) (by positivity))
  rw [logSize, ← mul_div_assoc, ← mul_pow, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem logMass_bound (m k : ℕ) (δ : ℝ) (hx : 0 < x) :
    logMass m k δ x ≤ logMajorant m k δ x := by
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (logSize_bound k hx) (pow_nonneg hx.le m)) (Real.exp_pos (-δ*x)).le
  refine hb.trans_eq ?_
  simp only [logMajorant, powerMass, Real.rpow_add hx, Real.rpow_natCast]
  ring

theorem powerMass_int (hq : -1 < q) (hδ : 0 < δ) :
    Integrable (powerMass q δ) posAxis := by
  simpa only [Real.rpow_one] using! integrableOn_rpow_mul_exp_neg_mul_rpow hq zero_lt_one hδ

theorem logMajorant_int (m k : ℕ) (hδ : 0 < δ) : Integrable (logMajorant m k δ) posAxis := by
  refine Integrable.const_mul (Integrable.add (powerMass_int ?_ hδ) (powerMass_int ?_ hδ)) _
  · linarith [Nat.cast_nonneg (α := ℝ) m]
  linarith [Nat.cast_nonneg (α := ℝ) m]

theorem logMass_int (m k : ℕ) (hδ : 0 < δ) : Integrable (logMass m k δ) posAxis := by
  refine (logMajorant_int m k hδ).mono' (Measurable.aestronglyMeasurable ?_) ?_
  · unfold logMass logSize; fun_prop
  filter_upwards [ae_posAxis] with x hx
  exact (Real.norm_of_nonneg (logMass_nonneg _ _ _ hx.le)).trans_le (logMass_bound _ _ _ hx)

theorem powerMass_zero (hq : 0 < q) (δ : ℝ) :
    Tendsto (powerMass q δ) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (powerMass q δ) 0 :=
    (Real.continuousAt_rpow_const 0 q (.inr hq.le)).mul (by fun_prop)
  have he : powerMass q δ 0 = 0 := by simp [powerMass, Real.zero_rpow hq.ne']
  simpa only [he] using (hc.continuousWithinAt (s := Set.Ioi 0)).tendsto

theorem logMass_zero (m k : ℕ) (δ : ℝ) : Tendsto (logMass (m+1) k δ) (𝓝[>] 0) (𝓝 0) := by
  have hn : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  refine squeeze_zero' (hn.mono fun _ hx => logMass_nonneg _ _ _ hx.le)
    (hn.mono fun _ hx => logMass_bound _ _ _ hx) ?_
  have hp : 0 < ((m+1:ℕ):ℝ) + 1/2 := by positivity
  have hq : 0 < ((m+1:ℕ):ℝ) + -1/2 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  simpa only [zero_add, mul_zero] using! (((powerMass_zero hp δ).add
    (powerMass_zero hq δ)).const_mul ((2:ℝ)^k))

theorem logMass_top (m k : ℕ) (hδ : 0 < δ) :
    Tendsto (logMass m k δ) atTop (𝓝 0) := by
  have hn := eventually_gt_atTop (0:ℝ)
  refine squeeze_zero' (hn.mono fun _ hx => logMass_nonneg _ _ _ hx.le)
    (hn.mono fun _ hx => logMass_bound _ _ _ hx) ?_
  have ht (q : ℝ) : Tendsto (powerMass q δ) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero q δ hδ
  simpa only [zero_add, mul_zero] using!
    ((ht (m+1/2)).add (ht (m+(-1/2)))).const_mul ((2:ℝ)^k)

end MirrorPeriods.Sunset