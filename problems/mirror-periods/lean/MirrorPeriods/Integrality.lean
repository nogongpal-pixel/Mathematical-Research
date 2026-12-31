module

public import MirrorPeriods.Source

/-!
# The two integrality assertions of Bleau and Sheridan

We prove integrality of the units on the full labelled relation monoids.
There is no primeness restriction on their indices. The proof does not
require the generation hypothesis or a distinguished nonzero vector.
-/

@[expose] public section
noncomputable section
open MvPowerSeries Finset
open scoped Classical

namespace MirrorPeriods.Lattice

variable {α ι : Type} {w : Wt α ι} {F G : QRing α}

def Pure (w : Wt α ι) (F : QRing α) : Prop :=
  ∀ k, coeff k F ≠ 0 → w k = 0

theorem pure_iff : Pure w F ↔ part w 0 F = F := by
  rw [MvPowerSeries.ext_iff]
  simp only [Pure, coeff_part, ite_eq_left_iff]
  grind only
theorem pure_part (w : Wt α ι) (F : QRing α) : Pure w (part w 0 F) := by
  simp +contextual [Pure, coeff_part]
theorem pure_one (w : Wt α ι) : Pure w 1 := by
  simp [Pure, coeff_one]

theorem part_mul (hF : Pure w F) (G : QRing α) (v : ι → ℤ) :
    part w v (F*G) = F * part w v G := by
  refine MvPowerSeries.ext fun k => ?_
  rw [coeff_part, coeff_mul, coeff_mul, ite_sum_zero]
  refine sum_congr rfl fun p hp => ?_
  by_cases h : coeff p.1 F = 0
  · simp [h]
  · simp [← mem_antidiagonal.mp hp, hF p.1 h, coeff_part, mul_ite]

theorem Pure.mul (hF : Pure w F) (hG : Pure w G) : Pure w (F*G) := by
  rw [pure_iff, part_mul hF, pure_iff.mp hG]
theorem Pure.pow (hF : Pure w F) (n : ℕ) : Pure w (F^n) := by
  induction n with
  | zero => simpa using pure_one w
  | succ n ih => simpa only [pow_succ] using ih.mul hF
theorem Pure.inv (hF : Pure w F) (hc : constantCoeff F ≠ 0) : Pure w (F⁻¹) := by
  rw [pure_iff, MvPowerSeries.eq_inv_iff_mul_eq_one hc, mul_comm, ← part_mul hF,
    MvPowerSeries.mul_inv_cancel _ hc, pure_iff.mp (pure_one _)]

theorem Pure.exp (hF : Pure w F) (hc : constantCoeff F = 0) : Pure w (expSeries F) := by
  intro k hk
  rw [coeff_expSeries hc] at hk
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero hk
  exact hF.pow i k (fun he => hi (by rw [he, zero_div]))

theorem const_part (w : Wt α ι) (F : QRing α) :
    constantCoeff (part w 0 F) = constantCoeff F := by
  simp only [← coeff_zero_eq_constantCoeff_apply, coeff_part, map_zero, ite_true]

theorem exp_const (hc : constantCoeff F = 0) : constantCoeff (expSeries F) = 1 := by
  simp [expSeries, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hc]

end MirrorPeriods.Lattice

namespace MirrorPeriods.Rows
open MirrorPeriods.Lattice Variables

variable {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def logMirror (c : Chart) (v : α → ι → ℤ) (ρ : α → β) (j : α) : QRing α :=
  numerator c v ρ j * (period c v ρ j)⁻¹

def mirror (c : Chart) (v : α → ι → ℤ) (ρ : α → β) (j : α) : QRing α :=
  expSeries (logMirror c v ρ j)

variable {v : α → ι → ℤ} {ρ : α → β}

theorem period_const (c : Chart) (v : α → ι → ℤ) (ρ : α → β) (j : α) :
    constantCoeff (period c v ρ j) = 1 := by
  have e := congrArg constantCoeff (inverse c ρ j)
  simpa only [map_mul, const_rational, denom_const, Int.cast_one, one_mul, map_one,
    period_eq, const_part] using e

theorem log_const (c : Chart) (v : α → ι → ℤ) (ρ : α → β) (j : α) :
    constantCoeff (logMirror c v ρ j) = 0 := by
  rw [logMirror, map_mul, numerator_eq, const_part, map_mul, sub_apply,
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero (const_vars ℚ _)]
  simp [signedLog, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem mirror_pure (c : Chart) (v : α → ι → ℤ) (ρ : α → β) (j : α) :
    Pure (weight c v ρ j) (mirror c v ρ j) := by
  apply Pure.exp _ (log_const c v ρ j)
  rw [logMirror, numerator_eq, period_eq]
  exact (pure_part _ _).mul ((pure_part _ _).inv (by simp [← period_eq, period_const]))

/-- Simultaneous theorem for A(1) and B in ordinary power series variables.
The map into original integer exponents is additive, and `relationEquiv`
is the inverse correspondence on all the admissible relations. -/
theorem integrality_contracting (hD : Contracting (delta v ρ)) (c : Chart) (j : α) :
    Integral (mirror c v ρ j) := by
  rw [mirror, logMirror, numerator_eq, period_eq, sub_apply]
  simpa only [rational_vars] using signed_integral_contracting hD (support_denom c v ρ j)
    (denom_const c ρ j) (inverse c ρ j) (const_vars ℤ (peers ρ j)) c.sign

theorem integrality (hD : Fano (delta v ρ)) (c : Chart) (j : α) :
    Integral (mirror c v ρ j) :=
  integrality_contracting hD.contracting c j

/-- A(1), naive components, with the relation lattice condition. -/
theorem conjecture_A1 (hD : Fano (delta v ρ)) (j : α) :
    Integral (mirror .naive v ρ j) ∧ Pure (weight .naive v ρ j) (mirror .naive v ρ j) ∧
    constantCoeff (mirror .naive v ρ j) = 1 :=
  ⟨integrality hD _ j, mirror_pure _ _ _ _, exp_const (log_const _ _ _ _)⟩

/-- B, true components, with the relation lattice condition in the shear chart. -/
theorem conjecture_B (hD : Fano (delta v ρ)) (j : α) :
    Integral (mirror .trueMap v ρ j) ∧ Pure (weight .trueMap v ρ j) (mirror .trueMap v ρ j) ∧
    constantCoeff (mirror .trueMap v ρ j) = 1 :=
  ⟨integrality hD _ j, mirror_pure _ _ _ _, exp_const (log_const _ _ _ _)⟩

end MirrorPeriods.Rows
