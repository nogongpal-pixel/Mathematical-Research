module

public import MirrorPeriods.Degree

/-!
# The extra harmonic quotient for a row in the true chart

The marked variable tracks the whole row sum. Its geometric denominator
therefore supplies the harmonic insertion for the base coordinate.
-/

@[expose] public section
noncomputable section
open MvPowerSeries Finset
open scoped Classical
namespace MirrorPeriods.Rows
open MirrorPeriods.Lattice Variables

variable {α β ι : Type}

def degreeAt (j : α) : Exp α →+ ℕ where
  toFun k := k j
  map_zero' := rfl
  map_add' _ _ := rfl

def flag (T : Finset α) (j : α) : Lattice.Ring α :=
  X j * (1 + vars ℤ T)

@[simp] theorem degreeAt_apply (j : α) (k : Exp α) : degreeAt j k = k j := rfl

theorem flag_const (T : Finset α) (j : α) : constantCoeff (flag T j) = 0 := by
  simp [flag]

theorem flag_graded [Fintype α] {T : Finset α} {j : α} (hj : j ∉ T) :
    Graded (degreeAt j) 1 (rational (flag T j)) := by
  have hx : rational (X j) = X j := by simp [rational]
  rw [flag, map_mul, hx, map_add, map_one, rational_vars, ← sub_X T, ← map_one (sub T), ← map_add]
  refine Graded.mul (n := 1) (m := 0) ?_ ?_
  · simp [Graded, X, coeff_monomial]
  intro k hk
  refine Finsupp.notMem_support_iff.mp fun hmem => hk ?_
  rw [coeff_sub, ite_eq_right (fun hs => hj (hs hmem))]

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

theorem flag_rest (ρ : α → β) (j : α) :
    (1 - rational (flag (peers ρ j) j)) * unprojected .trueMap ρ j = rest ρ j := by
  rw [unprojected, ← mul_assoc, ← map_one rational, ← map_sub]
  exact (congrArg (· * rest ρ j) (row_unit .trueMap j (peers ρ j))).trans (one_mul _)

theorem rest_graded (ρ : α → β) (j : α) :
    Graded (degreeAt j) 0 (rest ρ j) := by
  intro k hk
  refine Finsupp.notMem_support_iff.mp fun hmem => ?_
  obtain ⟨l, hl, hm⟩ := mem_biUnion.mp ((other_local ρ j).support hk hmem)
  exact mem_others.mp hl (mem_row.mp hm).symm

theorem total_insertion (v : α → ι → ℤ) (ρ : α → β) (j : α) :
    harmonicWeight (degreeAt j) (period .trueMap v ρ j) =
      part (weight .trueMap v ρ j) 0 (unprojected .trueMap ρ j *
        PowerSeries.subst (rational (flag (peers ρ j) j)) (signedLog 1)) := by
  rw [period_eq]
  refine (harmonic_insert_proj (flag_graded (self_not_mem ρ j)) ?_ _).symm
  simpa only [flag_rest] using rest_graded ρ j

def totalLog (v : α → ι → ℤ) (ρ : α → β) (j : α) : QRing α :=
  harmonicWeight (degreeAt j) (period .trueMap v ρ j) * (period .trueMap v ρ j)⁻¹

theorem totalLog_const (v : α → ι → ℤ) (ρ : α → β) (j : α) :
    constantCoeff (totalLog v ρ j) = 0 := by
  rw [totalLog, map_mul, ← coeff_zero_eq_constantCoeff_apply]
  simp [coeff_apply, harmonicWeight]

theorem totalLog_integral_contracting {v : α → ι → ℤ} {ρ : α → β} (hD : Contracting (delta v ρ)) (j : α) :
    Integral (expSeries (totalLog v ρ j)) := by
  rw [totalLog, total_insertion, period_eq]
  exact signed_integral_contracting hD (support_denom .trueMap v ρ j)
    (denom_const _ _ _) (inverse _ _ _) (flag_const _ _) 1

theorem totalLog_integral {v : α → ι → ℤ} {ρ : α → β} (hD : Fano (delta v ρ)) (j : α) :
    Integral (expSeries (totalLog v ρ j)) :=
  totalLog_integral_contracting hD.contracting j

end MirrorPeriods.Rows
