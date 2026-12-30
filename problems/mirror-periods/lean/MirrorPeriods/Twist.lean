module

public import MirrorPeriods.Quasisolution

/-!
# The sign change for the original lambda coordinates

The sign of a Laurent monomial of exponent m is (-1)^(sum m), even
if one entry is negative. The exponent used here is an integer.
-/

@[expose] public section
noncomputable section
open MvPowerSeries Finset
open scoped Classical
namespace MirrorPeriods.AS
open MirrorPeriods.Lattice Variables

variable {α ι : Type}

def adjust (a : Exp α →+ ℤ) (F : QRing α) : QRing α :=
  fun k => (-1:ℚ) ^ (a k) * coeff k F

theorem coeff_adjust (a : Exp α →+ ℤ) (F : QRing α) (k : Exp α) :
    coeff k (adjust a F) = (-1:ℚ) ^ (a k) * coeff k F := rfl

theorem adjust_mul (a : Exp α →+ ℤ) (F G : QRing α) :
    adjust a (F*G) = adjust a F * adjust a G := by
  refine MvPowerSeries.ext fun k => ?_
  rw [coeff_adjust, coeff_mul, coeff_mul, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [← mem_antidiagonal.mp hp, map_add, zpow_add₀ (by norm_num : (-1:ℚ) ≠ 0),
    coeff_adjust, coeff_adjust, mul_mul_mul_comm]

def twist (a : Exp α →+ ℤ) : QRing α →+* QRing α where
  toFun := adjust a
  map_zero' := MvPowerSeries.ext fun k => by simp [coeff_adjust]
  map_one' := MvPowerSeries.ext fun k => by
    simp +contextual [coeff_adjust, coeff_one, mul_ite]
  map_add' _ _ := MvPowerSeries.ext fun k => by simp [coeff_adjust, mul_add]
  map_mul' := adjust_mul a

theorem coeff_twist (a : Exp α →+ ℤ) (F : QRing α) (k : Exp α) :
    coeff k (twist a F) = (-1:ℚ) ^ (a k) * coeff k F := rfl

theorem const_twist (a : Exp α →+ ℤ) (F : QRing α) :
    constantCoeff (twist a F) = constantCoeff F := by
  simp only [← coeff_zero_eq_constantCoeff_apply, coeff_twist, map_zero, zpow_zero, one_mul]

variable {F : QRing α}

theorem twist_integral (a : Exp α →+ ℤ) (hF : Integral F) :
    Integral (twist a F) := by
  intro k
  obtain ⟨z, hz⟩ := hF k
  exact ⟨(if Even (a k) then 1 else -1) * z, by
    simp [coeff_twist, neg_one_zpow_eq_ite, hz, apply_ite Int.cast]⟩

theorem twist_pure (a : Exp α →+ ℤ) {w : Wt α ι} (hF : Pure w F) :
    Pure w (twist a F) := by
  intro k hk
  exact hF _ (right_ne_zero_of_mul (by simpa only [coeff_twist] using hk))

theorem twist_inv (a : Exp α →+ ℤ) (hF : constantCoeff F = 1) :
    twist a (F⁻¹) = (twist a F)⁻¹ := by
  rw [MvPowerSeries.eq_inv_iff_mul_eq_one (by simp [const_twist, hF]),
    ← map_mul, MvPowerSeries.inv_mul_cancel _ (by simp [hF]), map_one]

theorem twist_exp (a : Exp α →+ ℤ) (hF : constantCoeff F = 0) :
    twist a (expSeries F) = expSeries (twist a F) := by
  refine MvPowerSeries.ext fun k => ?_
  rw [coeff_twist, coeff_expSeries hF, coeff_expSeries ((const_twist a F).trans hF), mul_sum]
  simp only [← map_pow, coeff_twist, mul_div_assoc]

end MirrorPeriods.AS
