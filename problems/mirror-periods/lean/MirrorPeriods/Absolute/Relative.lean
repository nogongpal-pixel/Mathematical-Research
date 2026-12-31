module

public import MirrorPeriods.Support
public import Mathlib.Analysis.Convex.Intrinsic

/-!
# Separation in an affine span of any dimension
-/

@[expose] public section
noncomputable section
open scoped Pointwise
namespace MirrorPeriods.Lattice

variable {ι : Type} {D : Set (ι → ℝ)}

theorem intrinsic_translate (x : ι → ℝ) (D : Set (ι → ℝ)) :
    intrinsicInterior ℝ (x +ᵥ D) = x +ᵥ intrinsicInterior ℝ D :=
  (ContinuousAffineEquiv.constVAdd ℝ (ι → ℝ) x).intrinsicInterior_image D

theorem contracting_relative (hc : Convex ℝ D)
    (h : ∀ u : ι → ℤ, embed u ∈ intrinsicInterior ℝ D ↔ u = 0) :
    Contracting D := by
  have hz : 0 ∈ intrinsicInterior ℝ D := by simpa only [embed_zero] using (h 0).mpr rfl
  refine ⟨hc,intrinsicInterior_subset hz,?_⟩
  intro n hn v hv
  rw [embed_smul,Set.mem_smul_set] at hv
  obtain ⟨x,hx,e⟩ := hv
  apply (h v).mp
  by_cases he : n = 1
  · subst n
    simp only [Nat.sub_self,Nat.cast_zero,zero_smul,Nat.cast_one,one_smul] at e
    rwa [← e]
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  refine hc.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hz
    (subset_intrinsicClosure hx) ?_
  refine ⟨1/(n:ℝ),((n-1:ℕ):ℝ)/n,div_pos one_pos hp,
    div_pos (Nat.cast_pos.mpr (by omega)) hp,?_,?_⟩
  · rw [← add_div,← Nat.cast_one (R := ℝ),← Nat.cast_add,Nat.add_sub_cancel' hn,
      div_self hp.ne',Nat.cast_one]
  simp only [smul_zero,zero_add,div_eq_inv_mul,mul_smul,e,inv_smul_smul₀ hp.ne']

theorem contracting_translated (hc : Convex ℝ D) (z : ι → ℤ)
    (h : ∀ u : ι → ℤ, embed u ∈ intrinsicInterior ℝ (embed z +ᵥ D) ↔ u = z) :
    Contracting D := by
  refine contracting_relative hc fun u => ?_
  simpa [intrinsic_translate,Set.mem_vadd_set_iff_neg_vadd_mem,embed_add,vadd_eq_add]
    using h (z+u)

end MirrorPeriods.Lattice
