module

public import MirrorPeriods.SunsetExtra.AmbientSymmetry
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Elementary entire series dominated by an exponential
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open Finset MeasureTheory Filter
open scoped Topology


def entireSum (c : ℕ → ℂ) (z : ℂ) := ∑' k, c k * z^k

def eulerCoeff (c : ℕ → ℂ) (k : ℕ) := (k:ℂ) * c k

def ExpBound (c : ℕ → ℂ) (R : ℝ) := ∀ k, ‖c k‖ ≤ R^k / (k.factorial:ℝ)

variable {c : ℕ → ℂ} {R : ℝ}

theorem ExpBound.summable (hc : ExpBound c R) (z : ℂ) :
    Summable (fun k => c k * z^k) := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial (R * ‖z‖)) (fun k => ?_)
  rw [norm_mul, norm_pow, mul_pow, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (hc k) (by positivity)

theorem ExpBound.euler (hc : ExpBound c R) : ExpBound (eulerCoeff c) (2*R) := by
  intro k
  rw [eulerCoeff, norm_mul, Complex.norm_natCast, mul_pow, mul_div_assoc]
  exact mul_le_mul (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le) (hc k)
    (norm_nonneg _) (by positivity)

theorem ExpBound.deriv (hc : ExpBound c R) (z : ℂ) :
    HasDerivAt (entireSum c) (∑' k, c k * ((k:ℂ) * z^(k-1))) z := by
  let r := ‖z‖ + 1
  have hz : z ∈ Metric.ball (0:ℂ) r := by simp [r]
  refine hasDerivAt_tsum_of_isPreconnected (g := fun k t => c k * t^k)
    (g' := fun k t => c k * ((k:ℂ) * t^(k-1)))
    (Real.summable_pow_div_factorial (2*R*r)) Metric.isOpen_ball (convex_ball _ _).isPreconnected
    (fun k t _ => (hasDerivAt_pow k t).const_mul _) ?_ hz (hc.summable z) hz
  intro k t ht
  have hr : 1 ≤ r := le_add_of_nonneg_left (norm_nonneg _)
  have ht' : ‖t‖ ≤ r := (show ‖t‖ < r from by simpa using ht).le
  have hb : ‖t‖^(k-1) ≤ r^k :=
    (pow_le_pow_left₀ (norm_nonneg _) ht' _).trans
      (pow_le_pow_right₀ hr (Nat.sub_le _ _))
  rw [mul_left_comm, ← mul_assoc, ← eulerCoeff, norm_mul, norm_pow,
    mul_pow, ← div_mul_eq_mul_div]
  exact mul_le_mul (hc.euler k) hb (by positivity) ((norm_nonneg _).trans (hc.euler k))

theorem ExpBound.analytic (hc : ExpBound c R) (z : ℂ) :
    AnalyticAt ℂ (entireSum c) z :=
  Differentiable.analyticAt (fun t => (hc.deriv t).differentiableAt) z

theorem ExpBound.euler_deriv (hc : ExpBound c R) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (entireSum c) (entireSum (eulerCoeff c) z / z) z := by
  convert! hc.deriv z using 1
  rw [div_eq_iff hz, entireSum, ← tsum_mul_right]
  refine tsum_congr (fun k => ?_)
  cases k with
  | zero => simp [eulerCoeff]
  | succ k =>
  rw [eulerCoeff, Nat.add_sub_cancel, pow_succ]
  ring

/-- Ordinary and harmonic-weighted I-series. -/
def bWeight (b : Bool) (k : ℕ) := if b then hNumber k else 1
def bCoeff (b : Bool) (k : ℕ) : ℂ := (bWeight b k:ℂ) / (k.factorial:ℂ)^2
def besselSeries (b : Bool) := entireSum (bCoeff b)
abbrev besselI := besselSeries false
abbrev besselS := besselSeries true

theorem bWeight_nn (b : Bool) (k : ℕ) : 0 ≤ bWeight b k := by
  cases b <;> simp [bWeight, hNumber_nn]

theorem bWeight_le (b : Bool) (k : ℕ) : bWeight b k ≤ (k.factorial:ℝ) := by
  cases b
  · change (1:ℝ) ≤ k.factorial
    exact_mod_cast (show 1 ≤ k.factorial from Nat.factorial_pos k)
  exact (hNumber_le k).trans (by exact_mod_cast Nat.self_le_factorial k)

theorem bCoeff_bound (b : Bool) : ExpBound (bCoeff b) 1 := by
  intro k
  rw [bCoeff, norm_div, Complex.norm_real, Real.norm_of_nonneg (bWeight_nn b k),
    norm_pow, Complex.norm_natCast, one_pow]
  have hp : 0 < (k.factorial:ℝ) := by positivity
  field_simp
  exact bWeight_le b k

theorem bessel_hasSum (b : Bool) (z : ℂ) :
    HasSum (fun k => bCoeff b k * z^k) (besselSeries b z) :=
  ((bCoeff_bound b).summable z).hasSum

theorem bessel_analytic (b : Bool) (z : ℂ) : AnalyticAt ℂ (besselSeries b) z :=
  (bCoeff_bound b).analytic z

@[fun_prop] theorem bessel_cont (b : Bool) : Continuous (besselSeries b) :=
  continuous_iff_continuousAt.mpr fun z => (bessel_analytic b z).continuousAt

theorem bCoeff_norm (b : Bool) (k : ℕ) :
    ‖bCoeff b k‖ = bWeight b k / (k.factorial:ℝ)^2 := by
  rw [bCoeff, norm_div, Complex.norm_real, Real.norm_of_nonneg (bWeight_nn b k),
    norm_pow, Complex.norm_natCast]

theorem bessel_norm_hasSum (b : Bool) (z : ℂ) :
    HasSum (fun k => ((‖bCoeff b k * z^k‖:ℝ):ℂ)) (besselSeries b ‖z‖) := by
  refine (bessel_hasSum b ‖z‖).congr_fun (fun k => ?_)
  rw [norm_mul, norm_pow, bCoeff_norm]
  simp [bCoeff]

@[simp] theorem bessel_zero (b : Bool) : besselSeries b 0 = bCoeff b 0 := by
  refine (bessel_hasSum b 0).unique ?_
  refine (hasSum_ite_eq 0 (bCoeff b 0)).congr_fun (fun k => ?_)
  by_cases h : k = 0
  · simp [h]
  simp [h]

end MirrorPeriods.Sunset