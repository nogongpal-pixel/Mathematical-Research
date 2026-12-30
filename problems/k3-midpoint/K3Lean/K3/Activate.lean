import K3.FlowControl
import K3.Localization
import K3.FacetArea

/-! Conjugate closure of a symmetric comparison. Empty cells become active,
without changing their masses or the envelope. -/
noncomputable section
open Posture Filter MeasureTheory
namespace K3
open Average Convergence K3.Localization
namespace Activation
local instance activationCard : Fact (3 ≤ Fintype.card (Fin 4)) := ⟨by decide⟩

variable {k : ℕ} {v : Point k → ℝ}

def close (v : Point k → ℝ) (i : Point k) := Cone.Vcomp v (coord i)

theorem below (v : Point k → ℝ) (i : Point k) : close v i ≤ v i := Cone.Vcomp_le v i

theorem symmetric (hv : Site.IsSymmetric v) : Site.IsSymmetric (close v) := by
  have aux (σ : Equiv.Perm (Fin 4)) (a : Point k) : close v (σ • a) ≤ close v a := by
    apply ciSup_le
    intro y
    apply sub_le_iff_le_add'.mpr
    have u := Cone.feasible v (coord a) (σ⁻¹ • y)
    change minCost v (σ⁻¹ • y) ≤ pairing (coord a) (σ⁻¹ • y) + close v a at u
    rw [min_perm hv, pairing_coord, ← cost_smul σ a (σ⁻¹ • y), smul_inv_smul,
      ← pairing_coord] at u
    exact u
  intro σ a
  exact le_antisymm (aux σ a) (by simpa using aux σ⁻¹ (σ • a))

theorem preserved (v : Point k → ℝ) (y : Boundary) :
    Cone.Ucomp (close v) y = Cone.Ucomp v y := by
  apply le_antisymm
  · apply le_ciInf
    intro i
    exact (Cone.Ucomp_le _ i y).trans (add_le_add le_rfl (below v i))
  · exact le_ciInf fun i => Cone.feasible v (coord i) y

theorem active (v : Point k → ℝ) (i : Point k) : (cell (close v) i).Nonempty := by
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    ((min_cont v).sub (continuous_pairing (coord i))).continuousOn
  refine ⟨y, (Cone.Ucomp_cell _ i y).mpr ?_⟩
  rw [preserved]
  exact le_antisymm (Cone.feasible v (coord i) y)
    (le_sub_iff_add_le'.mp (ciSup_le (fun z => hy (Set.mem_univ z))))

theorem fixed {i : Point k} (hi : (cell v i).Nonempty) : close v i = v i :=
  Cone.Vcomp_grid hi

theorem idempotent (v : Point k → ℝ) : close (close v) = close v :=
  funext fun i => fixed (active v i)

theorem extend (v : Point k → ℝ) (i : Point k) : cell v i ⊆ cell (close v) i := by
  intro y hy
  rw [Cone.Ucomp_cell, preserved, fixed (show (cell v i).Nonempty from ⟨y,hy⟩)]
  exact (Cone.Ucomp_cell v i y).mp hy

variable [NeZero k]

theorem mass (hv : Site.IsSymmetric v) (i : Point k) :
    μ.real (cell (close v) i) = μ.real (cell v i) := by
  have h := Finset.sum_eq_sum_iff_of_le
    (s := Finset.univ) (fun a _ => measureReal_mono (μ := μ) (extend v a))
  rw [cell_sum (noTies_of_symmetric hv), cell_sum (noTies_of_symmetric (symmetric hv))] at h
  exact (h.mp rfl i (Finset.mem_univ _)).symm

theorem loss_le (hv : Site.IsSymmetric v) : pairingLoss (close v) ≤ pairingLoss v := by
  apply Finset.sum_le_sum
  intro a _
  unfold residual
  rw [mass hv]
  by_cases ha : (cell v a).Nonempty
  · rw [fixed ha]
  rw [Set.not_nonempty_iff_eq_empty.mp ha, measureReal_empty]
  exact mul_le_mul_of_nonpos_right
    (div_le_div_of_nonneg_right (sub_le_sub_left (below v a) _) (by norm_num))
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr measureReal_nonneg))

theorem lower (v : Point k → ℝ) (c : ℝ)
    (h : ∀ a, limitPotential (coord a) + c ≤ v a) (i : Point k) :
    limitPotential (coord i) + c ≤ close v i := by
  obtain ⟨y,hy⟩ := contact_left (site i)
  have hu : pairing (coord i) y + (limitPotential (coord i) + c) ≤ Cone.Ucomp v y := by
    apply le_ciInf
    intro j
    have t : objective (site i) y ≤ objective (site j) y := hy _
    rw [objective, objective, coe_site, coe_site] at t
    rw [← add_assoc]
    exact (add_le_add_left t c).trans (by rw [add_assoc]; exact add_le_add le_rfl (h j))
  exact le_of_add_le_add_left (hu.trans (Cone.feasible v (coord i) y))

end Activation
end K3

namespace K3.Activation
open Convergence K3.Localization Anchored

variable {r : ℕ}

theorem floor_fixed (p : Profile r) (hb : ∀ a, 0 ≤ p.v a) :
    close p.v (center r) = 0 := by
  refine le_antisymm ((below _ _).trans_eq p.anchor) ?_
  have hu : 0 ≤ Cone.Ucomp p.v (SimplexBoundary.vertex 3) :=
    le_ciInf fun a => add_nonneg (Convergence.pairing_nonneg _ _) (hb a)
  have hh := hu.trans (Cone.feasible _ (coord (center r)) _)
  rw [Cone.q, center_coord] at hh
  norm_num [faceCenter, pairing, Fin.sum_univ_succ, Pi.single_apply] at hh
  rw [close, center_coord]
  exact hh

private theorem floor_mul {x a : ℝ} (hx : x ≤ 0) (ha : a ≤ 1) : x ≤ x * a := by
  simpa using mul_le_mul_of_nonpos_left ha hx

theorem tip_fixed (p : Profile r) (h : ∀ a, p.χ a ≤ 1) :
    close p.v (mid (sample r)) = limitWeight + amplitude r := by
  apply le_antisymm ((below _ _).trans_eq p.value)
  rw [← limit_mid (sample r)]
  apply lower
  intro a
  exact add_le_add le_rfl (floor_mul (amplitude_neg r).le (h a))

theorem potential_nonneg {k : ℕ} [NeZero k] (a : Point k) : 0 ≤ limitPotential (coord a) := by
  obtain ⟨i, hi⟩ := a.exists_eq_zero
  have h := (dual_nonneg (SimplexBoundary.vertex i)).trans
    (dual_le (site a) _)
  rw [objective, coe_site] at h
  simpa [coord, pairing, Pi.single_apply, hi] using h

theorem simple_nonneg (ht : 0 ≤ limitWeight + amplitude r) (a : SiteR r) :
    0 ≤ (simple r).v a := by
  by_cases ha : isMid a
  · obtain ⟨σ, rfl⟩ := ha
    rw [(simple r).symmetric σ _, Profile.value]
    exact ht
  rw [simple_off ha]
  exact potential_nonneg a

def exampleWeights (r : ℕ) := close (simple r).v

theorem example_spec (ht : 0 ≤ limitWeight + amplitude r) :
    Site.IsSymmetric (exampleWeights r) ∧ (∀ a, (cell (exampleWeights r) a).Nonempty) ∧
    exampleWeights r (center r) = 0 ∧
    exampleWeights r (mid (sample r)) = limitWeight + amplitude r ∧
    ∀ a, limitPotential (coord a) + amplitude r ≤ exampleWeights r a ∧
        exampleWeights r a ≤ limitPotential (coord a) := by
  have hu (a : SiteR r) : (simple r).χ a ≤ 1 := (le_abs_self _).trans (simple_bound r a)
  refine ⟨symmetric (simple r).symmetric, active _, floor_fixed _ (simple_nonneg ht),
    tip_fixed _ hu, fun a => ⟨?_,(below _ _).trans ?_⟩⟩
  · apply lower
    exact fun b => add_le_add le_rfl
      (floor_mul (amplitude_neg r).le (hu b))
  · apply add_le_of_nonpos_right
    apply mul_nonpos_of_nonpos_of_nonneg (amplitude_neg _).le
    simp only [simple]
    split <;> simp

end K3.Activation
