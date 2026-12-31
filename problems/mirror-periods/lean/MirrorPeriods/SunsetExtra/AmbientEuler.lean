module

public import MirrorPeriods.SunsetExtra.AmbientEntire

/-!
# The Euler differential equations for the two Bessel series
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open Finset MeasureTheory Filter
open scoped Topology


def besselD (b : Bool) := entireSum (eulerCoeff (bCoeff b))

abbrev besselID := besselD false
abbrev besselSD := besselD true

theorem besselD_sum (b : Bool) (z : ℂ) :
    HasSum (fun k => eulerCoeff (bCoeff b) k * z^k) (besselD b z) :=
  ((bCoeff_bound b).euler.summable z).hasSum

@[simp] theorem besselD_zero (b : Bool) : besselD b 0 = 0 := by
  refine (besselD_sum b 0).unique ?_
  have h (k : ℕ) : eulerCoeff (bCoeff b) k * (0:ℂ)^k = 0 := by
    cases k <;> simp [eulerCoeff]
  simp [h]

theorem besselD_analytic (b : Bool) (z : ℂ) : AnalyticAt ℂ (besselD b) z :=
  (bCoeff_bound b).euler.analytic z

@[fun_prop] theorem besselD_cont (b : Bool) : Continuous (besselD b) :=
  continuous_iff_continuousAt.mpr fun z => (besselD_analytic b z).continuousAt

theorem bessel_DD_coeff (b : Bool) (k : ℕ) :
    eulerCoeff (eulerCoeff (bCoeff b)) (k+1) =
      bCoeff b k + (if b then eulerCoeff (bCoeff false) (k+1) else 0) := by
  have hn : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hm : (k.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  cases b <;> simp [eulerCoeff, bCoeff, bWeight, Nat.factorial_succ, hNumber_succ]
  all_goals field_simp

theorem bessel_DD (b : Bool) (z : ℂ) :
    entireSum (eulerCoeff (eulerCoeff (bCoeff b))) z =
      z * besselSeries b z + (if b then besselID z else 0) := by
  have h₁ := (bessel_hasSum b z).mul_left z
  have h₂ : HasSum (fun k => (if b then eulerCoeff (bCoeff false) (k+1) else 0) * z^(k+1))
      (if b then besselID z else 0) := by
    cases b
    · simp
    simpa [eulerCoeff] using (hasSum_nat_add_iff' 1).mpr (besselD_sum false z)
  refine (((bCoeff_bound b).euler.euler.summable z).hasSum).unique ?_
  rw [← hasSum_nat_add_iff' 1, sum_range_one]
  rw [show eulerCoeff (eulerCoeff (bCoeff b)) 0 * z^0 = 0 by simp [eulerCoeff], sub_zero]
  refine (h₁.add h₂).congr_fun fun k => ?_
  rw [bessel_DD_coeff, pow_succ]
  ring

variable {z : ℂ}

theorem bessel_deriv (b : Bool) (hz : z ≠ 0) :
    HasDerivAt (besselSeries b) (besselD b z / z) z :=
  (bCoeff_bound b).euler_deriv hz

theorem besselID_deriv (hz : z ≠ 0) :
    HasDerivAt besselID (besselI z) z := by
  have h := (bCoeff_bound false).euler.euler_deriv hz
  simpa [bessel_DD, mul_div_cancel_left₀ _ hz] using! h

theorem besselSD_deriv (hz : z ≠ 0) :
    HasDerivAt besselSD (besselS z + besselID z / z) z := by
  have h := (bCoeff_bound true).euler.euler_deriv hz
  simpa [bessel_DD, add_div, mul_div_cancel_left₀ _ hz] using! h

theorem besselI_zero : besselI 0 = 1 := by
  simp [besselI, bCoeff, bWeight]

theorem besselS_zero : besselS 0 = 0 := by
  simp [besselS, bCoeff, bWeight]

end MirrorPeriods.Sunset