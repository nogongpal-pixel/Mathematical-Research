import K3.Model

/-! Exact coupling of the normalized K3 diagram and a comparison diagram. -/

open Posture MeasureTheory
noncomputable section

namespace K3

local instance : Fact (3 ≤ Fintype.card (Fin 4)) := ⟨by decide⟩

variable {k : ℕ} {v : Point k → ℝ}

/-- Transition mass from a comparison cell to the actual equal-area cell. -/
def overlap (v : Point k → ℝ) (α β : Point k) : ℝ :=
  μ.real (cell v α ∩ cell weight β)

theorem overlap_order {α β : Point k} {y : Boundary}
    (hy : y ∈ cell v α ∩ cell weight β) :
    weight β - v β ≤ weight α - v α := by
  linarith only [hy.1 β, hy.2 α]

theorem overlap_nonneg (v : Point k → ℝ) (α β : Point k) :
    0 ≤ ((weight α - v α) - (weight β - v β)) * overlap v α β := by
  by_cases hm : μ (cell v α ∩ cell weight β) = 0
  · simp [overlap, Measure.real, hm]
  obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero hm
  exact mul_nonneg (sub_nonneg.mpr (overlap_order hy)) measureReal_nonneg

theorem noTies_of_symmetric (hv : Site.IsSymmetric v) : NoTies v := by
  exact Site.IsSymmetric.nullTies (ν := μ) (v := fun α => v α * k)
    (fun σ α => congrArg (· * (k : ℝ)) (hv σ α))

theorem weight_noTies (k : ℕ) : NoTies (weight (k := k)) :=
  noTies_of_symmetric weight_symmetric

variable [NeZero k]

theorem cell_sum_on (ht : NoTies v) (s : Set Boundary) :
    ∑ α, μ.real (cell v α ∩ s) = μ.real s := by
  have h : Laguerre.NullTies (μ.restrict s) cost (fun α => v α * k) :=
    fun _ _ hab => le_antisymm ((Measure.restrict_le_self _).trans_eq (ht hab)) bot_le
  simpa only [cell_scale, cellVolumes_cost, measureReal_restrict_apply_univ,
    measureReal_restrict_apply (measurableSet_lagCell _ _)] using
    Laguerre.sum_cellVolumes_of_nullTies continuous_cost h

theorem overlap_row (v : Point k → ℝ) (α : Point k) :
    ∑ β, overlap v α β = μ.real (cell v α) := by
  simpa only [overlap, Set.inter_comm] using cell_sum_on (weight_noTies k) (cell v α)

theorem overlap_col (ht : NoTies v) (β : Point k) :
    ∑ α, overlap v α β = μ.real (cell weight β) :=
  cell_sum_on ht (cell weight β)

/-- The factors of two for half-costs and full areas cancel.
This representation is valid for any test function on sites. -/
theorem residual_overlap (ht : NoTies v) (d : Point k → ℝ) :
    (∑ α, d α / 2 * residual v α) =
      ∑ α, ∑ β, (d α - d β) * overlap v α β := by
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, overlap_row]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, overlap_col ht, residual]
  ring

/-- The sign of the pairing in (18) holds independently of a geometric refinement. -/
theorem pairing_nonneg (ht : NoTies v) :
    0 ≤ ∑ α, (weight α - v α) / 2 * residual v α := by
  rw [residual_overlap ht (fun α => weight α - v α)]
  exact Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun β _ => overlap_nonneg v α β

end K3
