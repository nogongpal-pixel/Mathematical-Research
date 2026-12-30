module

public import MirrorPeriods.Integrality

/-!
# Exponentiating a difference of formal logarithms

The auxiliary variable t allows use of the power series identity for
exp(tF) exp(tG). The order bounds make evaluation at t = 1 finite.
-/

@[expose] public section
noncomputable section
open MvPowerSeries Finset
namespace MirrorPeriods.Lattice
open MirrorPeriods.Specialization

variable {α : Type} {F G : QRing α}

def auxExp (F : QRing α) : Series α ℚ :=
  PowerSeries.rescale F (PowerSeries.exp (QRing α))

theorem auxExp_coeff (F : QRing α) (n : ℕ) :
    PowerSeries.coeff n (auxExp F) = F^n * C (1 / (n.factorial : ℚ)) := by
  simp [auxExp, PowerSeries.coeff_exp, MvPowerSeries.algebraMap_apply]

theorem auxExp_filtered (hF : constantCoeff F = 0) : Filtered (auxExp F) := by
  intro n
  rw [auxExp_coeff]
  exact (le_order_pow_of_constantCoeff_eq_zero n hF).trans (le_trans le_self_add le_order_mul)

theorem exp_atOne (hF : constantCoeff F = 0) : atOne (auxExp F) = expSeries F := MvPowerSeries.ext fun k => by
  simp [coeff_atOne, auxExp_coeff, coeff_expSeries hF, coeff_mul_C, div_eq_mul_inv]

theorem exp_add (hF : constantCoeff F = 0) (hG : constantCoeff G = 0) :
    expSeries (F+G) = expSeries F * expSeries G := by
  rw [← exp_atOne (by simp [hF, hG] : constantCoeff (F+G) = 0), ← exp_atOne hF,
    ← exp_atOne hG, ← mul_atOne (auxExp_filtered hF) (auxExp_filtered hG)]
  exact congrArg atOne (PowerSeries.exp_mul_exp_eq_exp_add F G).symm

theorem exp_zero (α : Type) : expSeries (0 : QRing α) = 1 := by
  rw [← exp_atOne (map_zero _)]
  simpa [auxExp, PowerSeries.rescale_zero] using atOne_C (1 : QRing α)

theorem Integral.mul (hF : Integral F) (hG : Integral G) : Integral (F * G) := by
  obtain ⟨P, rfl⟩ := (integral_iff F).mp hF
  obtain ⟨Q, rfl⟩ := (integral_iff G).mp hG
  exact (integral_iff _).mpr ⟨P * Q, map_mul _ _ _⟩

theorem Integral.inv (hF : Integral F) (hc : constantCoeff F = 1) :
    Integral (F⁻¹) := by
  obtain ⟨P, rfl⟩ := (integral_iff F).mp hF
  have hP : constantCoeff P = 1 := by simpa [const_rational] using hc
  refine (integral_iff _).mpr ⟨inv1 P, ?_⟩
  rw [MvPowerSeries.eq_inv_iff_mul_eq_one (by simp [hc]), mul_comm, ← map_mul, unit hP, map_one]

theorem exp_neg (hF : constantCoeff F = 0) : expSeries (-F) = (expSeries F)⁻¹ := by
  rw [MvPowerSeries.eq_inv_iff_mul_eq_one (by simp [exp_const hF]),
    ← exp_add (by simp [hF]) hF, neg_add_cancel, exp_zero]

theorem integral_exp_sub (hF : constantCoeff F = 0) (hG : constantCoeff G = 0)
    (hf : Integral (expSeries F)) (hg : Integral (expSeries G)) :
    Integral (expSeries (F-G)) := by
  rw [sub_eq_add_neg, exp_add hF (by simp [hG]), exp_neg hG]
  exact hf.mul (hg.inv (exp_const hG))

end MirrorPeriods.Lattice
