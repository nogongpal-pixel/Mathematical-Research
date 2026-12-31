module

public import MirrorPeriods.IndexExtra.Volume
public import Mathlib.LinearAlgebra.Determinant

/-!
# Top tensors as separately alternating blocks
-/

@[expose] public section
namespace MirrorPeriods.Index

open Module Finset

variable {n k : ℕ} {x : Cone n}

abbrev FrameArgs (x : Cone n) := Arg n → ProjectiveTangent x
abbrev Blocks (x : Cone n) (k : ℕ) := Fin k → FrameArgs x

noncomputable def tangentBasis (hn : 2 ≤ n) (x : Cone n) :
    Basis (Arg n) ℂ (ProjectiveTangent x) :=
  (finBasisOfFinrankEq ℂ _ (projective_tangent_dim hn x)).reindex
    (Fintype.equivFinOfCardEq (args_card hn)).symm

theorem volume_basis (hn : 2 ≤ n) (x : Cone n) : volume x (tangentBasis hn x) ≠ 0 :=
  ((volume x).map_basis_ne_zero_iff _).mpr (volume_nonzero x)

theorem top_swap (hn : 2 ≤ n) (A : AlternatingMap ℂ (ProjectiveTangent x) ℂ (Arg n))
    (u v : FrameArgs x) : A u * volume x v = A v * volume x u := by
  rw [A.eq_smul_basis_det (tangentBasis hn x),(volume x).eq_smul_basis_det (tangentBasis hn x)]
  simp only [smul_apply,smul_eq_mul]
  ring

/-- The standard test for a tensor of k top forms. Each of the k argument
blocks varies by an alternating n-linear map. -/
def BlockAlternating (f : Blocks x k → ℂ) : Prop :=
  ∀ (v : Blocks x k) (i : Fin k),
    ∃ A : AlternatingMap ℂ (ProjectiveTangent x) ℂ (Arg n),
      ∀ w, f (Function.update v i w) = A w

noncomputable def volumePower (x : Cone n) (v : Blocks x k) : ℂ :=
  ∏ i, volume x (v i)

theorem volumePower_basis (hn : 2 ≤ n) (x : Cone n) (k : ℕ) :
    volumePower x (fun _ : Fin k => tangentBasis hn x) ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => volume_basis hn x

theorem block_volume (c : ℂ) :
    BlockAlternating (x := x) (k := k) (fun v => c * volumePower x v) := by
  intro v i
  refine ⟨(c * ∏ j ∈ univ.erase i, volume x (v j)) • volume x,?_⟩
  intro w
  dsimp only [volumePower]
  rw [← mul_prod_erase _ _ (mem_univ i),Function.update_self,smul_apply,smul_eq_mul]
  have h : (∏ j ∈ univ.erase i, volume x (Function.update v i w j)) =
      ∏ j ∈ univ.erase i, volume x (v j) := by
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [h]
  ring

noncomputable def replaceBlocks (s : Finset (Fin k)) (u v : Blocks x k) : Blocks x k :=
  fun i => if i ∈ s then u i else v i

theorem replaceBlocks_insert {s : Finset (Fin k)} (u v : Blocks x k) (i : Fin k) :
    replaceBlocks (insert i s) u v = Function.update (replaceBlocks s u v) i (u i) := by
  funext j
  by_cases hj : j = i
  · subst j; simp [replaceBlocks]
  simp [replaceBlocks,hj,Function.update_of_ne]

variable {f : Blocks x k → ℂ}

theorem BlockAlternating.update (hf : BlockAlternating f) (hn : 2 ≤ n)
    (v : Blocks x k) (i : Fin k) (w : FrameArgs x) :
    f (Function.update v i w) * volume x (v i) = f v * volume x w := by
  obtain ⟨A,hA⟩ := hf v i
  rw [hA,top_swap hn A,← hA (v i)]
  rw [Function.update_eq_self]

theorem BlockAlternating.swap (hf : BlockAlternating f) (hn : 2 ≤ n)
    (s : Finset (Fin k)) (u v : Blocks x k) :
    f (replaceBlocks s u v) * ∏ i ∈ s, volume x (v i) =
      f v * ∏ i ∈ s, volume x (u i) := by
  induction s using Finset.induction_on with
  | empty =>
    have h : replaceBlocks ∅ u v = v := by
      funext i
      simp [replaceBlocks]
    simp [h]
  | insert i s hi ih =>
    rw [replaceBlocks_insert,prod_insert hi,prod_insert hi,← mul_assoc]
    have h := hf.update hn (replaceBlocks s u v) i (u i)
    have he : replaceBlocks s u v i = v i := ite_eq_right hi
    rw [he] at h
    rw [h]
    linear_combination volume x (u i) * ih

theorem BlockAlternating.cross (hf : BlockAlternating f) (hn : 2 ≤ n)
    (u v : Blocks x k) : f u * volumePower x v = f v * volumePower x u := by
  have h : replaceBlocks univ u v = u := by
    funext i
    simp [replaceBlocks]
  simpa only [volumePower,h] using hf.swap hn univ u v

theorem BlockAlternating.coefficient (hf : BlockAlternating f) (hn : 2 ≤ n) :
    ∃! c : ℂ, ∀ u : Blocks x k, f u = c * volumePower x u := by
  let v : Blocks x k := fun _ => tangentBasis hn x
  have hv : volumePower x v ≠ 0 := volumePower_basis hn _ _
  refine ⟨f v / volumePower x v,?_,?_⟩
  · intro u
    apply mul_right_cancel₀ hv
    rw [hf.cross hn u v]
    field_simp
  intro c hc
  exact (eq_div_iff hv).mpr (hc v).symm

noncomputable def scaleBlocks (z : ℂˣ) (v : Blocks x k) : Blocks (z • x) k :=
  fun j i => projectivePush (y := z • x) (scale_homogeneous n z) rfl (v j i)

noncomputable def diagonalBlocks (g : Diagonal n) (v : Blocks x k) : Blocks (g • x) k :=
  fun j i => projectivePush (y := g • x) (diag_homogeneous g) rfl (v j i)

theorem scale_volumePower (z : ℂˣ) (v : Blocks x k) :
    volumePower (z • x) (scaleBlocks z v) = volumePower x v := by
  exact prod_congr rfl fun j _ => volume_grading x z (v j)

theorem diagonal_volumePower (g : Diagonal n) (v : Blocks x k) :
    volumePower (g • x) (diagonalBlocks g v) =
      (chi n (project n g):ℂ)^k * volumePower x v := by
  have h : volumePower (g • x) (diagonalBlocks g v) =
      ∏ j, (chi n (project n g):ℂ) * volume x (v j) :=
    prod_congr rfl fun j _ => volume_pullback x g (v j)
  rw [h,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]; rfl

end MirrorPeriods.Index
