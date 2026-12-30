module

public import MirrorPeriods.Exponential
public import MirrorPeriods.Reflexive

/-!
# A(2) fails with exactly the same definitions as the integrality theorem

This module identifies the independently computed four-row example with
the general formulas, including the Minkowski sum and the formal exponential.
-/

@[expose] public section
noncomputable section
open MvPowerSeries Finset
open scoped Classical Pointwise
namespace MirrorPeriods.Rows
open MirrorPeriods.Lattice Variables

variable {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

omit [DecidableEq α] [Fintype α] in
theorem total_asInt (T : Finset α) (k : Exp α) : total T (asInt k) = count T k := by
  simp only [total, asInt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ← Nat.cast_sum, Int.toNat_natCast, count]

theorem naive_period (v : α → ι → ℤ) (ρ : α → β) (j : α) (k : Exp α) :
    coeff k (period .naive v ρ j) =
      if relation v (asInt k) = 0 then ∏ i, multi (row ρ i) k else 0 := by
  have he (i : β) : multinomial (row ρ i) (asInt k) = multi (row ρ i) k := by
    rw [multinomial, total_asInt, multi_eq]
    simp [fac, asInt]
  simp only [coeff_apply, period, markedPeriod, remaining, others, decode_naive,
    ite_eq_left (show 0 ≤ asInt k j from Int.natCast_nonneg _), he,
    mul_prod_erase univ (fun i => multi (row ρ i) k) (mem_univ (ρ j))]

theorem naive_numerator (v : α → ι → ℤ) (ρ : α → β) (j : α) (k : Exp α) :
    coeff k (numerator .naive v ρ j) =
      coeff k (period .naive v ρ j) *
        (harmonic (count (row ρ (ρ j)) k) - harmonic (k j)) := by
  simp only [coeff_apply, numerator, period, markedNumerator, markedPeriod, decode_naive]
  rw [total_asInt]
  simp [asInt, ite_mul, mul_right_comm]

end MirrorPeriods.Rows

namespace MirrorPeriods.BS
def rowMap : Index → Fin 4 := ![0, 0, 1, 1, 2, 2, 3]

theorem labels : Rows.row rowMap = ![({0,1} : Finset Index), {2,3}, {4,5}, {6}] := by decide

theorem same_delta : Rows.delta v rowMap = delta := by
  rw [Rows.delta, Fin.sum_univ_four]
  simp [Rows.cell, labels, delta, triangle]
  rfl
theorem same_period : Rows.period .naive v rowMap 4 = φ₀ := by
  refine MvPowerSeries.ext fun k => ?_
  rw [Rows.naive_period, labels, Fin.prod_univ_four, coeff_apply, φ₀]
  simp [Variables.multi_eq, Variables.count, Nat.factorial_ne_zero, comb, V, Rows.asInt,
    Rows.relation]
theorem same_numerator : Rows.numerator .naive v rowMap 4 = φ₃₁ := by
  refine MvPowerSeries.ext fun k => ?_
  rw [Rows.naive_numerator, same_period, labels, show rowMap 4 = 2 from rfl]
  simp [Variables.count, coeff_apply, φ₃₁]

theorem same_log : Rows.logMirror .naive v rowMap 4 = logNaive := by
  rw [Rows.logMirror, same_period, same_numerator, logNaive]

theorem same_map : Rows.mirror .naive v rowMap 4 = naive := by
  refine MvPowerSeries.ext fun k => ?_
  rw [Rows.mirror, MirrorPeriods.Lattice.coeff_expSeries (Rows.log_const _ _ _ _), same_log,
    coeff_apply, naive]
  refine (tsum_eq_sum fun n hn => ?_).symm
  rw [vanish k n (lt_of_le_of_lt (Finsupp.le_degree _ _) (not_lt.mp (mt mem_range.mpr hn))),
    zero_div]

/-- The single data set satisfies both positive integrality conclusions,
and violates both the proposed sign inequality and the one for the unit. -/
theorem negative :
    MirrorPeriods.Lattice.Fano (Rows.delta v rowMap) ∧
    Rows.weight .naive v rowMap 4 m = 0 ∧
    coeff m (Rows.logMirror .naive v rowMap 4) = -4 ∧
    coeff m (Rows.mirror .naive v rowMap 4) = -4 := by
  rw [same_log, same_map, same_delta]
  refine ⟨⟨?_, zero_interior, unique_interior⟩, ?_, log_coefficient, naive_coefficient⟩
  · exact (((convex_convexHull ℝ _).add (convex_convexHull ℝ _)).add
      (convex_convexHull ℝ _)).add (convex_convexHull ℝ _)
  · simpa only [Rows.weight, AddMonoidHom.comp_apply, Rows.decode_naive] using! in_kernel

theorem not_conjecture_A2 :
    ¬ ∀ (u : Index → Lattice) (r : Index → Fin 4),
      (∀ x : Lattice, ∃ k : Index → ℤ, ∑ i, k i • u i = x) →
      MirrorPeriods.Lattice.Fano (Rows.delta u r) →
      ∀ (j : Index) (k : Exponent), Rows.weight .naive u r j k = 0 →
        0 ≤ coeff k (Rows.logMirror .naive u r j) := by
  intro h
  have hp := h v rowMap spans negative.1 4 m negative.2.1
  norm_num [negative.2.2.1] at hp

open MirrorPeriods.Lattice

theorem fails_omission : ¬ Rows.RowOmission v rowMap := by
  intro h
  have he := Rows.log_nonnegative h 4 m
  norm_num [negative.2.2.1] at he

theorem nonreflexive : ¬ Reflexive (Rows.delta v rowMap) :=
  fun h => fails_omission (Rows.omission_reflexive h 4)

end MirrorPeriods.BS
