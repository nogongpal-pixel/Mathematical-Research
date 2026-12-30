module

public import MirrorPeriods.Positive

/-!
# Nonnegativity of the naive mirror map under row omission
-/

@[expose] public section
noncomputable section
open MvPowerSeries Finset
open scoped Classical
namespace MirrorPeriods.Rows
open MirrorPeriods.Lattice Variables

variable {α β ι : Type} [Fintype α]

/-- For each nonzero lattice vector one row can be omitted so that
the remaining generators no longer produce that vector. -/
def RowOmission (v : α → ι → ℤ) (ρ : α → β) : Prop :=
  ∀ u : ι → ℤ, u ≠ 0 → ∃ i : β, ∀ k : Exp α, (∀ x, ρ x = i → k x = 0) →
    relation v (asInt k) ≠ u

variable [DecidableEq α] [Fintype β] [DecidableEq β]
variable {v : α → ι → ℤ} {ρ : α → β}

theorem naive_prod (ρ : α → β) (j : α) :
    unprojected .naive ρ j = ∏ i, sub (row ρ i) Harmonic.geom := by
  rw [unprojected, rest, others, ← mul_prod_erase univ _ (mem_univ (ρ j))]
  refine congrArg (· * _) (left_inv_eq_right_inv ?_ (geom_unit _))
  rw [mul_comm, ← full_row, vars, sum_insert (self_not_mem ρ j), add_comm, ← sub_sub]
  simpa [rowP, vars, rational]
    using row_unit .naive j (peers ρ j)

theorem cancel_row (ρ : α → β) (j : α) (i : β) :
    (1 - vars ℚ (row ρ i)) * unprojected .naive ρ j =
      ∏ l ∈ univ.erase i, sub (row ρ l) Harmonic.geom := by
  rw [naive_prod, ← mul_prod_erase univ _ (mem_univ i), ← mul_assoc, geom_unit, one_mul]

theorem omitted_zero (h : RowOmission v ρ) (j : α) (u : ι → ℤ) (hu : u ≠ 0) :
    ∃ T : Finset α, part (weight .naive v ρ j) u
      ((1 - vars ℚ T) * unprojected .naive ρ j) = 0 := by
  obtain ⟨i, hi⟩ := h u hu
  refine ⟨row ρ i, MvPowerSeries.ext fun k => ?_⟩
  rw [cancel_row, coeff_part, weight, AddMonoidHom.comp_apply, decode_naive, map_zero, ite_eq_right_iff]
  intro he
  by_contra hk
  have ht := Local.prod (fun l _ => Local.regular (row ρ l)) (disjoint ρ (univ.erase i))
  refine hi k (fun x hx => Finsupp.notMem_support_iff.mp fun hmem => ?_) he
  obtain ⟨l, hl, hlx⟩ := mem_biUnion.mp (ht.support hk hmem)
  exact (mem_erase.mp hl).1 ((mem_row.mp hlx).symm.trans hx)

omit [Fintype β] in
theorem peers_nonnegative (ρ : α → β) (j : α) :
    Nonnegative (sub (peers ρ j) (signedLog Chart.naive.sign)) := by
  intro k
  simp only [coeff_sub, signedLog, Chart.sign, PowerSeries.coeff_mk, Int.cast_one, one_pow, multi]
  exact iteInduction (fun _ => by positivity) (fun _ => le_rfl)

theorem log_nonnegative (h : RowOmission v ρ) (j : α) :
    Nonnegative (logMirror .naive v ρ j) := by
  rw [logMirror, numerator_eq, period_eq]
  refine normalized_positive ?_ (omitted_zero h j) (peers_nonnegative ρ j)
  simpa only [period_eq, const_part] using period_const .naive v ρ j

theorem mirror_nonnegative (h : RowOmission v ρ) (j : α) :
    Nonnegative (mirror .naive v ρ j) := (log_nonnegative h j).exp (log_const _ _ _ _)

theorem positivity (hD : Fano (delta v ρ)) (h : RowOmission v ρ) (j : α) (k : Exp α) :
    ∃ n : ℕ, (n : ℚ) = coeff k (mirror .naive v ρ j) := by
  obtain ⟨z, hz⟩ := (conjecture_A1 hD j).1 k
  have h0 : 0 ≤ z := by exact_mod_cast (hz.symm ▸ mirror_nonnegative h j k : (0:ℚ) ≤ z)
  exact ⟨z.toNat, by rw [← Int.cast_natCast, Int.toNat_of_nonneg h0, hz]⟩

omit [DecidableEq α] [DecidableEq β] [Fintype β] in
theorem omission_single [Subsingleton β] (v : α → ι → ℤ) (ρ : α → β) (j : α) :
    RowOmission v ρ := by
  intro u hu
  refine ⟨ρ j, fun k hk => ?_⟩
  have hk0 : k = 0 := Finsupp.ext fun x => hk x (Subsingleton.elim _ _)
  simpa [hk0] using hu.symm

end MirrorPeriods.Rows
