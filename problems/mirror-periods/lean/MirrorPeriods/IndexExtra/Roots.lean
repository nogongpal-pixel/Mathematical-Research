module

public import MirrorPeriods.IndexExtra.Weights
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Rational phases and actual complex roots of unity
-/

@[expose] public section
namespace MirrorPeriods.Index

open Complex

/-- The scalar corresponding to a rational phase, as a complex unit. -/
noncomputable def phaseUnit (t : ℚ) : ℂˣ :=
  Units.mk0 (exp ((t:ℂ) * (2*Real.pi*I))) (exp_ne_zero _)

noncomputable def zeta (d : ℤ) := phaseUnit (1/d)

variable {d k : ℤ} {t : ℚ} {z : ℂˣ}

theorem phaseUnit_add (t u : ℚ) : phaseUnit (t+u) = phaseUnit t * phaseUnit u := by
  apply Units.ext
  simp [phaseUnit, add_mul, exp_add]

theorem phaseUnit_zpow (t : ℚ) (k : ℤ) : phaseUnit t ^ k = phaseUnit (k*t) := by
  apply Units.ext
  rw [Units.val_zpow_eq_zpow_val]
  simp [phaseUnit, mul_assoc, exp_int_mul]

theorem phaseUnit_one (t : ℚ) : phaseUnit t = 1 ↔ ∃ k : ℤ, t = k := by
  have hπ : (2:ℂ)*Real.pi*I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  rw [Units.ext_iff, phaseUnit, Units.val_one, Units.val_mk0, exp_eq_one_iff]
  apply exists_congr
  intro k
  rw [mul_left_inj' hπ]
  exact_mod_cast Iff.rfl

theorem zeta_zpow (d k : ℤ) : zeta d ^ k = phaseUnit ((k:ℚ)/d) := by
  rw [zeta, phaseUnit_zpow]
  simp [div_eq_mul_inv]

theorem zeta_zpow_iff (hd : d ≠ 0) (k : ℤ) : zeta d ^ k = 1 ↔ d ∣ k := by
  rw [zeta_zpow, phaseUnit_one]
  simpa [div_eq_mul_inv] using clear_fraction k 1 d (by exact_mod_cast hd)

theorem zeta_self (d : ℤ) : zeta d ^ d = 1 := by
  by_cases h : d = 0
  · simp [h]
  exact (zeta_zpow_iff h d).mpr (dvd_refl _)

theorem zeta_surjective (hd : d ≠ 0) (hz : z^d = 1) : ∃ k : ℤ, z = zeta d ^ k := by
  have hx : exp ((d:ℂ)*log z) = 1 := by
    rw [exp_int_mul, exp_log (Units.ne_zero _), ← Units.val_zpow_eq_zpow_val, hz]
    rfl
  obtain ⟨k,hk⟩ := exp_eq_one_iff.mp hx
  refine ⟨k, ?_⟩
  rw [zeta_zpow, Units.ext_iff, phaseUnit, Units.val_mk0]
  push_cast
  have hh : log z = k/(d:ℂ) * (2*Real.pi*I) := by
    rw [div_mul_eq_mul_div, eq_div_iff (by exact_mod_cast hd), mul_comm]
    exact hk
  rw [← hh, exp_log (Units.ne_zero _)]

theorem zeta_reduce {a : ℤ} (ha : a ≠ 0) (d : ℤ) : zeta (a*d) ^ a = zeta d := by
  rw [zeta_zpow, zeta]
  push_cast
  congr 1
  rw [← mul_one (a:ℚ), mul_assoc, one_mul, mul_div_mul_left _ _ (by exact_mod_cast ha)]

theorem zeta_two : (zeta 2 : ℂ) = -1 := by
  rw [zeta, phaseUnit, Units.val_mk0]
  push_cast
  rw [show (1:ℂ)/2*(2*Real.pi*I) = Real.pi*I by ring]
  exact exp_pi_mul_I

end MirrorPeriods.Index
