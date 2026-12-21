import LadderBox.GapOrder
import Mathlib.LinearAlgebra.Determinant

/-!
# Signed cumulative-gap matrix

A sign count for each list determines the two outward half-axes.
Every off-diagonal dependence comes from strictly nearer zero on the same
half-axis, so only the identity contributes in the determinant formula.
-/

namespace LadderBox.OrderedGaps

open Finset Matrix

variable {n : ℕ} (c : Bool → ℕ)

def depth (a : Gap n) : ℕ :=
  if a.2.val < c a.1 then c a.1 - a.2.val else a.2.val + 1 - c a.1

noncomputable def gapMatrix (n : ℕ) : Matrix (Gap n) (Gap n) ℝ :=
  Matrix.of fun a b =>
    (if b ∈ posPath a.1 (c a.1) a.2 then (1 : ℝ) else 0) -
    (if b ∈ negPath a.1 (c a.1) a.2 then 1 else 0)

theorem gapMatrix_depth {a b : Gap n} (h : gapMatrix c n a b ≠ 0) :
    a = b ∨ depth c b < depth c a := by
  have hm : b ∈ posPath a.1 (c a.1) a.2 ∨ b ∈ negPath a.1 (c a.1) a.2 :=
    or_iff_not_imp_left.mpr fun hp => by_contra fun hn => h (by simp only
      [gapMatrix, Matrix.of_apply, if_neg hp, if_neg hn, sub_zero])
  exact hm.elim (fun hp =>
    have he := (mem_posPath _ _).mp hp
    if h₂ : a.2 = b.2 then Or.inl (Prod.ext he.1.symm h₂)
    else Or.inr (by
      simp only [depth, he.1]
      split_ifs <;> omega)) (fun hn =>
    have he := (mem_negPath _ _).mp hn
    if h₂ : a.2 = b.2 then Or.inl (Prod.ext he.1.symm h₂)
    else Or.inr (by
      simp only [depth, he.1]
      split_ifs <;> omega))

theorem gapMatrix_diag (a : Gap n) : |gapMatrix c n a a| = 1 := by
  exact if ha : a.2.val < c a.1 then by simp [gapMatrix, ha, not_le.mpr ha]
    else by simp [gapMatrix, ha, le_of_not_gt ha]

theorem gapMatrix_perm (σ : Equiv.Perm (Gap n)) (hσ : σ ≠ 1) :
    (∏ a, gapMatrix c n (σ a) a) = 0 :=
  by_contra fun hz =>
    have h : ∀ a, σ a = a ∨ depth c a < depth c (σ a) := fun a =>
      gapMatrix_depth c ((prod_ne_zero_iff.mp hz) a (mem_univ _))
    have hb : ∃ a, σ a ≠ a := not_forall.mp (fun he => hσ (Equiv.ext he))
    have hs : ∑ a : Gap n, depth c a < ∑ a : Gap n, depth c (σ a) :=
      sum_lt_sum (fun a _ => (h a).elim (fun he => (congrArg (depth c) he).ge) LT.lt.le)
        (hb.elim fun a ha => ⟨a, mem_univ _, (h a).resolve_left ha⟩)
    hs.ne (Equiv.sum_comp σ (depth c)).symm

theorem gapMatrix_det (n : ℕ) : |(gapMatrix c n).det| = 1 :=
  have hx : ∀ σ : Equiv.Perm (Gap n), σ ≠ 1 →
      Equiv.Perm.sign σ • (∏ a, gapMatrix c n (σ a) a) = 0 :=
    fun σ h => by rw [gapMatrix_perm c σ h, smul_zero]
  by simp [Matrix.det_apply, Fintype.sum_eq_single 1 hx, abs_prod, gapMatrix_diag]

noncomputable def reconstruct (n : ℕ) : (Gap n → ℝ) →ₗ[ℝ] (Gap n → ℝ) :=
  Matrix.toLin' (gapMatrix c n)

theorem reconstruct_apply (g : Gap n → ℝ) (a : Gap n) :
    reconstruct c n g a = position g a.1 (c a.1) a.2 := by
  simp only [reconstruct, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, gapMatrix, Matrix.of_apply,
    sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, position, posPath, negPath, sum_filter,
    mem_filter, mem_univ, true_and]

end LadderBox.OrderedGaps
