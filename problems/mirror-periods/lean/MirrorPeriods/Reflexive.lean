module

public import MirrorPeriods.Omission

/-!
# Reflexivity implies row omission

Use the integral supporting inequalities at lattice distance one.
For any integral direction choose an inequality that detects it, and
show that at most one row can contain a negative generator.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace MirrorPeriods.Lattice

variable {ι : Type} [Fintype ι] {D : Set (ι → ℝ)}

def IntegralNormal (L : (ι → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ u : ι → ℤ, ∃ m : ℤ, L (embed u) = m

/-- For a lattice polytope with zero in its interior, this is the
integral supporting-halfspace definition of reflexivity. -/
structure Reflexive (D : Set (ι → ℝ)) : Prop where
  bounded : Bornology.IsBounded D
  convex : Convex ℝ D
  zero : 0 ∈ interior D
  separate : ∀ y ∉ D, ∃ L : (ι → ℝ) →ₗ[ℝ] ℝ, IntegralNormal L ∧
    (∀ x ∈ D, -1 ≤ L x) ∧ L y < -1

theorem Reflexive.detect (h : Reflexive D) {u : ι → ℤ} (hu : u ≠ 0) :
    ∃ L : (ι → ℝ) →ₗ[ℝ] ℝ, IntegralNormal L ∧ (∀ x ∈ D, -1 ≤ L x) ∧
      L (embed u) < 0 := by
  obtain ⟨C, hC, hle⟩ := h.bounded.exists_pos_norm_le
  have hn : 0 < ‖embed u‖ := norm_pos_iff.mpr fun he => hu
    (funext fun i => by simpa [embed] using congrFun he i)
  obtain ⟨t, ht⟩ := exists_gt (C / ‖embed u‖)
  have ht0 := (div_pos hC hn).trans ht
  have hex : C < ‖t • embed u‖ := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos ht0] using (div_lt_iff₀ hn).mp ht
  obtain ⟨L, hL, hb, he⟩ := h.separate _ (fun hm => hex.not_ge (hle _ hm))
  rw [map_smul, smul_eq_mul] at he
  exact ⟨L, hL, hb, by nlinarith⟩

omit [Fintype ι] in
theorem IntegralNormal.neg {L : (ι → ℝ) →ₗ[ℝ] ℝ} (h : IntegralNormal L)
    {u : ι → ℤ} (hu : L (embed u) < 0) : L (embed u) ≤ -1 := by
  obtain ⟨m, hm⟩ := h u
  rw [hm] at hu ⊢
  exact_mod_cast (Int.le_sub_one_of_lt (show m < 0 by exact_mod_cast hu))

theorem Reflexive.fano (h : Reflexive D) : Fano D := by
  refine ⟨h.convex, h.zero, fun u hu => ?_⟩
  by_contra hn
  obtain ⟨L, hL, hb, hneg⟩ := h.detect hn
  have hc : Continuous (fun t : ℝ => t • embed u) := continuous_id.smul continuous_const
  have ht : ∀ᶠ t : ℝ in nhds 1, t • embed u ∈ D :=
    (hc.continuousAt (x := 1)).eventually (mem_interior_iff_mem_nhds.mp (by simpa using hu))
  obtain ⟨t, ht1, hm⟩ := ht.exists_gt
  have he := hb _ hm
  rw [map_smul, smul_eq_mul] at he
  nlinarith [hL.neg hneg]

end MirrorPeriods.Lattice

namespace MirrorPeriods.Rows
open MirrorPeriods.Lattice Variables
variable {α β ι : Type} [Fintype α] [Fintype β] [DecidableEq β] {v : α → ι → ℤ} {ρ : α → β}

theorem two_cells {x y : α} (h : ρ x ≠ ρ y) :
    embed (v x) + embed (v y) ∈ delta v ρ := by
  refine (Set.mem_finsetSum _ _ _).mpr
    ⟨fun i => (if i = ρ x then embed (v x) else 0) + if i = ρ y then embed (v y) else 0, ?_, ?_⟩
  · intro i _
    by_cases hx : i = ρ x
    · simpa [hx, h] using in_cell v (mem_row.mpr hx.symm)
    by_cases hy : i = ρ y
    · simpa [hx, hy, h.symm] using in_cell v (mem_row.mpr hy.symm)
    · simp [hx, hy, cell_zero]
  · simp [sum_add_distrib]

omit [Fintype β] [DecidableEq β] in
theorem embed_relation (v : α → ι → ℤ) (k : Exp α) :
    embed (relation v (asInt k)) = ∑ x, (k x : ℝ) • embed (v x) := by
  funext i
  simp [embed, relation, asInt, Finset.sum_apply]

theorem negative_row {L : (ι → ℝ) →ₗ[ℝ] ℝ} (hL : IntegralNormal L)
    (hb : ∀ z ∈ delta v ρ, -1 ≤ L z) (j : α) :
    ∃ i : β, ∀ x, ρ x ≠ i → 0 ≤ L (embed (v x)) := by
  by_cases he : ∃ x, L (embed (v x)) < 0
  · obtain ⟨x, hx⟩ := he
    refine ⟨ρ x, fun y hy => le_of_not_gt fun hneg => ?_⟩
    have h := hb _ (two_cells hy)
    rw [map_add] at h
    linarith [hL.neg hx]
  · exact ⟨ρ j, fun x _ => le_of_not_gt fun hn => he ⟨x, hn⟩⟩

variable [Fintype ι]

theorem omission_reflexive (h : Reflexive (delta v ρ)) (j : α) :
    RowOmission v ρ := by
  intro u hu
  obtain ⟨L, hL, hb, hn⟩ := h.detect hu
  obtain ⟨i, hi⟩ := negative_row hL hb j
  refine ⟨i, fun k hk he => hn.not_ge ?_⟩
  rw [← he, embed_relation, map_sum]
  refine sum_nonneg fun x _ => ?_
  rw [map_smul, smul_eq_mul]
  by_cases hx : ρ x = i
  · simp [hk x hx]
  · exact mul_nonneg (Nat.cast_nonneg _) (hi x hx)

variable [DecidableEq α]

theorem positivity_reflexive (h : Reflexive (delta v ρ)) (j : α) :
    Nonnegative (logMirror .naive v ρ j) ∧
    ∀ k : Exp α, ∃ n : ℕ, (n : ℚ) = MvPowerSeries.coeff k (mirror .naive v ρ j) :=
  ⟨log_nonnegative (omission_reflexive h j) j, positivity h.fano (omission_reflexive h j) j⟩

end MirrorPeriods.Rows
