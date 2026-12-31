module

public import MirrorPeriods.SunsetExtra.PreLocal
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Truncated exponentials and the logarithmic change of basis
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Finset

/-- Coefficient of h to the power i in the formal exponential of xh. -/
def eCoeff (x : ℂ) (i : ℕ) := x^i / (i.factorial:ℂ)

/-- Multiplication by the formal exponential at a fixed h-degree. -/
def twist (x : ℂ) (a : ℕ → ℂ) (j : ℕ) :=
  ∑ i ∈ range (j+1), eCoeff x i * a (j-i)

variable {n i j : ℕ} {x z : ℂ}

theorem eCoeff_zero (x : ℂ) : eCoeff x 0 = 1 := by
  simp [eCoeff]

theorem eCoeff_one (x : ℂ) : eCoeff x 1 = x := by
  simp [eCoeff]

theorem twist_zero (a : ℕ → ℂ) (j : ℕ) : twist 0 a j = a j := by
  simp [twist,Finset.sum_range_succ',eCoeff]

theorem twist_zero_index (a : ℕ → ℂ) (x : ℂ) : twist x a 0 = a 0 := by
  simp [twist,eCoeff_zero]

theorem twist_exp (x y : ℂ) (j : ℕ) : twist x (eCoeff y) j = eCoeff (x+y) j := by
  rw [twist,eCoeff,add_pow,Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : (j.choose i:ℂ) * (i.factorial:ℂ) * ((j-i).factorial:ℂ) = j.factorial :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial (mem_range_succ_iff.mp hi)
  unfold eCoeff
  have hi' : (i.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hj' : (j.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk' : ((j-i).factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp
  linear_combination -(x^i * y^(j-i)) * h

theorem twist_as_product (x : ℂ) (a : ℕ → ℂ) :
    PowerSeries.mk (twist x a) = PowerSeries.mk (eCoeff x) * PowerSeries.mk a := by
  apply PowerSeries.ext
  intro j
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk,twist]

theorem twist_twist (x y : ℂ) (a : ℕ → ℂ) (j : ℕ) :
    twist x (twist y a) j = twist (x+y) a j := by
  have h : twist x (eCoeff y) = eCoeff (x+y) := funext (twist_exp x y)
  have he : PowerSeries.mk (twist x (twist y a)) = PowerSeries.mk (twist (x+y) a) := by
    rw [twist_as_product,twist_as_product,twist_as_product,← mul_assoc,
      ← twist_as_product,h]
  simpa only [PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff j) he

theorem eCoeff_analytic {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z) (i : ℕ) :
    AnalyticAt ℂ (fun v => eCoeff (f v) i) z := by
  exact (hf.fun_pow i).div_const

theorem twist_analytic {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z) {a : ℕ → ℂ → ℂ}
    (ha : ∀ i ≤ j, AnalyticAt ℂ (a i) z) :
    AnalyticAt ℂ (fun v => twist (f v) (fun i => a i v) j) z := by
  unfold twist
  exact Finset.analyticAt_fun_sum _ fun i _ => (eCoeff_analytic hf i).mul (ha _ (Nat.sub_le _ _))

theorem log_slit_analytic (hz : z ∈ Complex.slitPlane) : AnalyticAt ℂ Complex.log z := by
  apply DifferentiableOn.analyticAt _ (Complex.isOpen_slitPlane.mem_nhds hz)
  exact fun _ h => (Complex.hasDerivAt_log h).differentiableAt.differentiableWithinAt

theorem eCoeff_deriv {f : ℂ → ℂ} {d : ℂ} (hf : HasDerivAt f d z) (i : ℕ) :
    HasDerivAt (fun v => eCoeff (f v) (i+1)) (eCoeff (f z) i * d) z := by
  unfold eCoeff
  convert (hf.fun_pow (i+1)).div_const ((i+1).factorial:ℂ) using 1
  rw [Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul]
  have h : ((i+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hi : (i.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

def ePrev (x : ℂ) (i : ℕ) := if i = 0 then 0 else eCoeff x (i-1)

theorem eCoeff_log_deriv (hz : z ∈ Complex.slitPlane) (i : ℕ) :
    HasDerivAt (fun v => eCoeff (Complex.log v) i) (ePrev (Complex.log z) i / z) z := by
  cases i with
  | zero => simp [eCoeff_zero,ePrev]; exact hasDerivAt_const _ _
  | succ i => simpa [ePrev,div_eq_mul_inv] using eCoeff_deriv (Complex.hasDerivAt_log hz) i

def frobeniusLocal (A : ℕ → ℂ → ℂ) (j : ℕ) (z : ℂ) :=
  twist (Complex.log z) (fun i => preLocal A i z) j

def frobeniusAmbient (A : ℕ → ℂ → ℂ) (j : ℕ) (z : ℂ) :=
  twist (Complex.log z) (fun i => A i z) j

def localSeries (n : ℕ) (A : ℕ → ℂ → ℂ) (j : ℕ) (z : ℂ) :=
  twist (-sourceLog n z) (fun i => preLocal A i z) j

def logTarget (n : ℕ) (z : ℂ) := Complex.log z + sourceLog n z

variable {B : ℕ → ℕ → ℝ} {A : ℕ → ℂ → ℂ} {L : ℕ → ℝ}

theorem localSeries_logTarget (n : ℕ) (A : ℕ → ℂ → ℂ) (z : ℂ) (j : ℕ) :
    localSeries n A j z =
      twist (-logTarget n z) (fun i => frobeniusLocal A i z) j := by
  unfold localSeries frobeniusLocal logTarget
  rw [twist_twist,neg_add_rev,add_assoc,neg_add_cancel,add_zero]

theorem AmbientLaw.localSeries_analytic (h : AmbientLaw n B A L)
    (hn : 4 ≤ n) (hj : j ≤ n) : AnalyticOnNhd ℂ (localSeries n A j) sourceDomain := by
  intro z hz
  exact twist_analytic (a := preLocal A) (log_analytic_domain hn z hz).neg
    (fun _ hi => h.preLocal_analytic (hi.trans hj) z hz)

theorem AmbientLaw.localSeries_linear (h : AmbientLaw n B A L)
    (hn : 4 ≤ n) (hz : ‖z‖ < 1) : localSeries n A 1 z = 0 := by
  simp [localSeries,twist,Finset.sum_range_succ,eCoeff_zero,eCoeff_one,
    h.preLocal_one hn hz,show preLocal A 0 z = 1 by rfl]

private theorem preLocal_log_sum (A : ℕ → ℂ → ℂ) (j : ℕ) (z : ℂ) :
    (∑ i ∈ range (j+1+1), ePrev (Complex.log z) i * preLocal A (j+1-i) z) =
      frobeniusLocal A j z := by
  rw [sum_range_succ']; simp [ePrev,frobeniusLocal,twist]

private theorem preLocal_deriv_sum (h : AmbientLaw n B A L) (hj : j < n)
    (hz : z ∈ sourceDomain) :
    (∑ i ∈ range (j+1+1), eCoeff (Complex.log z) i * (z * deriv (preLocal A (j+1-i)) z)) =
      frobeniusAmbient A j z - frobeniusLocal A j z := by
  rw [sum_range_succ,Nat.sub_self,show deriv (preLocal A 0) z = 0 by simp [preLocal],
    mul_zero,mul_zero,add_zero,frobeniusAmbient,frobeniusLocal,twist,twist,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := mem_range_succ_iff.mp hi
  rw [show j+1-i = j-i+1 by omega,
    h.preLocal_euler (by omega : j-i < n) hz,mul_sub]

theorem AmbientLaw.frobenius_deriv (h : AmbientLaw n B A L) (hj : j < n)
    (hz : z ∈ sourceDomain) (hz' : z ∈ Complex.slitPlane) :
    HasDerivAt (frobeniusLocal A (j+1)) (frobeniusAmbient A j z / z) z := by
  let D := fun i => ePrev (Complex.log z) i / z * preLocal A (j+1-i) z +
    eCoeff (Complex.log z) i * deriv (preLocal A (j+1-i)) z
  have he : frobeniusAmbient A j z / z = ∑ i ∈ range (j+1+1), D i := by
    rw [div_eq_iff (Complex.slitPlane_ne_zero hz'),Finset.sum_mul]
    have hD : ∀ i, D i * z = ePrev (Complex.log z) i * preLocal A (j+1-i) z +
        eCoeff (Complex.log z) i * (z * deriv (preLocal A (j+1-i)) z) := by
      intro i
      have hne := Complex.slitPlane_ne_zero hz'
      unfold D
      field_simp
    simp_rw [hD]
    rw [Finset.sum_add_distrib,preLocal_log_sum,preLocal_deriv_sum h hj hz,add_sub_cancel]
  rw [he]
  unfold frobeniusLocal twist
  refine HasDerivAt.fun_sum fun i _ => ?_
  exact (eCoeff_log_deriv hz' i).mul
    (h.preLocal_analytic (show j+1-i ≤ n by omega) z hz).differentiableAt.hasDerivAt

end MirrorPeriods.Sunset
