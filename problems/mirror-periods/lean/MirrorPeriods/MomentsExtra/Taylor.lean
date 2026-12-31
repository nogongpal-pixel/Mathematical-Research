module

public import MirrorPeriods.MomentsExtra.BetaLaw
public import MirrorPeriods.MomentsExtra.Measure
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Taylor series at zero compatible with the formal mirror map
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Moments

open Finset PowerSeries Filter
open scoped Topology


abbrev CPS := PowerSeries ℂ

def taylorPS (f : ℂ → ℂ) : CPS :=
  PowerSeries.mk fun n => iteratedDeriv n f 0 / (n.factorial : ℂ)

def complexify : PS →+* CPS := PowerSeries.map (algebraMap ℝ ℂ)

@[simp] theorem coeff_taylor (f : ℂ → ℂ) (n : ℕ) :
    coeff n (taylorPS f) = iteratedDeriv n f 0 / (n.factorial : ℂ) := coeff_mk _ _

@[simp] theorem coeff_complexify (a : PS) (n : ℕ) :
    coeff n (complexify a) = ((coeff n a : ℝ) : ℂ) := coeff_map _ _ _

@[simp] theorem taylor_constant (f : ℂ → ℂ) : constantCoeff (taylorPS f) = f 0 := by
  simp [← coeff_zero_eq_constantCoeff_apply]

@[simp] theorem complexify_constant (a : PS) :
    constantCoeff (complexify a) = ((constantCoeff a : ℝ) : ℂ) := by
  simp only [← coeff_zero_eq_constantCoeff_apply, coeff_complexify]

@[simp] theorem taylor_const (a : ℂ) : taylorPS (fun _ => a) = C a := by
  refine PowerSeries.ext fun n => ?_
  cases n <;> simp [iteratedDeriv_const, coeff_C]

@[simp] theorem taylor_id : taylorPS id = X := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeff_taylor, iteratedDeriv_id, coeff_X]
  by_cases h : n = 1 <;> simp [h]

variable {f g : ℂ → ℂ}

theorem taylor_add (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorPS (fun z => f z + g z) = taylorPS f + taylorPS g := by
  refine PowerSeries.ext fun n => ?_
  rw [map_add, coeff_taylor, coeff_taylor, coeff_taylor,
    iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

theorem taylor_sub (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorPS (fun z => f z - g z) = taylorPS f - taylorPS g := by
  refine PowerSeries.ext fun n => ?_
  rw [map_sub, coeff_taylor, coeff_taylor, coeff_taylor,
    iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

theorem taylor_mul (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorPS (fun z => f z * g z) = taylorPS f * taylorPS g := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_taylor,
    iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have h : (n.choose i : ℂ) * i.factorial * (n-i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [coeff_taylor, coeff_taylor]
  have he (j : ℕ) : (j.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp [he]
  linear_combination iteratedDeriv i f 0 * iteratedDeriv (n-i) g 0 * h

theorem taylor_congr (h : f =ᶠ[𝓝 0] g) : taylorPS f = taylorPS g := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_taylor, coeff_taylor, h.iteratedDeriv_eq n]

theorem taylor_deriv (f : ℂ → ℂ) : taylorPS (deriv f) = derivative (taylorPS f) := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_derivative, coeff_taylor, coeff_taylor, Nat.factorial_succ, iteratedDeriv_succ',
    Nat.cast_mul, Nat.cast_succ]
  have hn : (n:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [mul_comm ((n:ℂ)+1), ← div_div, div_mul_cancel₀ _ hn]

@[simp] theorem complexify_C (x : ℝ) : complexify (C x) = C (x:ℂ) := map_C _ _

theorem complexify_derivative (a : PS) :
    complexify (derivative a) = derivative (complexify a) := by
  refine PowerSeries.ext fun n => ?_
  simp [coeff_derivative]

theorem series_unique {u v a : CPS} (hc : constantCoeff u = constantCoeff v)
    (hu : derivative u = u * a) (hv : derivative v = v * a) : u = v := by
  let d := u-v
  have hd : derivative d = d * a := by
    rw [show d = u-v from rfl, map_sub, hu, hv, sub_mul]
  have h0 : constantCoeff d = 0 := by
    rw [show d = u-v from rfl, map_sub, hc, sub_self]
  refine sub_eq_zero.mp (PowerSeries.ext fun n => ?_)
  change coeff n d = _
  rw [map_zero]
  induction n using Nat.strong_induction_on with | h n ih =>
  cases n with
  | zero => exact (coeff_zero_eq_constantCoeff_apply d).trans h0
  | succ n =>
  have he : coeff n (d*a) = 0 := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact sum_eq_zero fun i hi => by rw [ih i (mem_range.mp hi), zero_mul]
  rw [← hd, coeff_derivative] at he
  exact (mul_eq_zero.mp he).resolve_right (by exact_mod_cast Nat.succ_ne_zero n)

theorem taylor_exp (hf : AnalyticAt ℂ f 0) {a : PS}
    (ht : taylorPS f = complexify a) (h0 : constantCoeff a = 0) :
    taylorPS (fun z => Complex.exp (f z)) = complexify (exponential a) := by
  have h : deriv (fun z => Complex.exp (f z)) =ᶠ[𝓝 0]
      fun z => Complex.exp (f z) * deriv f z :=
    hf.eventually_analyticAt.mono fun z hz => hz.differentiableAt.hasDerivAt.cexp.deriv
  have hs : derivative (exponential a) = exponential a * derivative a := by
    rw [exponential, derivative_subst (HasSubst.of_constantCoeff_zero' h0), derivative_exp]
  have hf0 : f 0 = 0 := by
    simpa [h0] using congrArg constantCoeff ht
  refine series_unique (a := derivative (complexify a)) ?_ ?_ ?_
  · simp [hf0, const_exp _ h0]
  · rw [← taylor_deriv, taylor_congr h, taylor_mul
      (f := fun z => Complex.exp (f z)) hf.cexp hf.deriv, taylor_deriv, ht]
  rw [← complexify_derivative, hs, map_mul, complexify_derivative]

theorem taylor_hasSum {r : ℝ} (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    {z : ℂ} (hz : z ∈ Metric.ball 0 r) :
    HasSum (fun n => coeff n (taylorPS f) * z ^ n) (f z) := by
  convert Complex.hasSum_taylorSeries_on_ball hf hz using 1
  ext n
  simp only [coeff_taylor, smul_eq_mul, sub_zero, div_eq_mul_inv, mul_comm, mul_left_comm]

/-- The complex plane slit along the real ray [1,∞). -/
def slit : Set ℂ := {z | z.re < 1 ∨ z.im ≠ 0}

theorem slit_open : IsOpen slit :=
  (isOpen_lt Complex.continuous_re continuous_const).union
    (isOpen_ne_fun Complex.continuous_im continuous_const)

theorem zero_mem_slit : (0:ℂ) ∈ slit := Or.inl (by simp)

theorem ball_subset_slit : Metric.ball (0:ℂ) 1 ⊆ slit :=
  fun z hz => Or.inl ((Complex.re_le_norm z).trans_lt (by simpa using hz))

theorem slit_star : StarConvex ℝ 0 slit := by
  intro z hz a b ha hb hab
  simp only [smul_zero, zero_add, slit, Set.mem_ofPred_eq, Complex.smul_re, Complex.smul_im,
    smul_eq_mul] at *
  rcases hb.eq_or_lt with rfl | hb
  · simp
  rcases hz with hr | hi
  · exact Or.inl ((mul_lt_mul_of_pos_left hr hb).trans_le (by linarith))
  exact Or.inr (mul_ne_zero hb.ne' hi)

theorem slit_connected : IsPreconnected slit :=
  (slit_star.isPathConnected zero_mem_slit).isConnected.isPreconnected

theorem taylor_unique (hf : AnalyticOnNhd ℂ f slit) (hg : AnalyticOnNhd ℂ g slit)
    (he : taylorPS f = taylorPS g) : Set.EqOn f g slit := by
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg slit_connected zero_mem_slit ?_
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
  have h := taylor_hasSum (hf.differentiableOn.mono ball_subset_slit) hz
  rw [he] at h
  exact h.unique (taylor_hasSum (hg.differentiableOn.mono ball_subset_slit) hz)

end MirrorPeriods.Moments
