module

public import MirrorPeriods.IndexExtra.LocalFrame
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Projective tangent spaces and their dimension
-/

@[expose] public section
namespace MirrorPeriods.Index

open Module

variable {n : ℕ}

noncomputable def tangentAt (x : Cone n) : Submodule ℂ (Ambient n) :=
  LinearMap.ker (differential x.coord).toLinearMap

noncomputable def eulerTangent (x : Cone n) : tangentAt x :=
  ⟨eulerVector x.coord,euler_tangent x⟩

noncomputable def vertical (x : Cone n) : Submodule ℂ (tangentAt x) := ℂ ∙ eulerTangent x

/-- Tangent vectors represented on the smooth cone modulo the Euler direction. -/
abbrev ProjectiveTangent (x : Cone n) := tangentAt x ⧸ vertical x

theorem tangent_dim (hn : 2 ≤ n) (x : Cone n) : finrank ℂ (tangentAt x) = n+1 := by
  have hd : (differential x.coord).toLinearMap.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro c
    refine ⟨c • normal x,?_⟩
    change differential x.coord (c • normal x) = c
    rw [map_smul,normal_deriv,smul_eq_mul,mul_one]
  have h := LinearMap.finrank_range_add_finrank_ker (differential x.coord).toLinearMap
  rw [hd,finrank_top,finrank_self,finrank_pi,coord_size hn] at h
  unfold tangentAt
  omega

theorem projective_tangent_dim (hn : 2 ≤ n) (x : Cone n) :
    finrank ℂ (ProjectiveTangent x) = n := by
  have he : eulerTangent x ≠ 0 := fun h => euler_nonzero x (congrArg Subtype.val h)
  have hv : finrank ℂ (vertical x) = 1 := finrank_span_singleton he
  have h := (vertical x).finrank_quotient_add_finrank
  rw [hv,tangent_dim hn] at h
  exact Nat.add_right_cancel h

noncomputable def tangentLift (x : Cone n) : ProjectiveTangent x →ₗ[ℂ] tangentAt x :=
  Classical.choose ((vertical x).mkQ.exists_rightInverse_of_surjective (vertical x).range_mkQ)

theorem tangentLift_right (x : Cone n) (v : ProjectiveTangent x) :
    (vertical x).mkQ (tangentLift x v) = v := by
  have he := Classical.choose_spec ((vertical x).mkQ.exists_rightInverse_of_surjective
    (vertical x).range_mkQ)
  exact LinearMap.congr_fun he v

theorem tangent_lifts {x : Cone n} (a b : tangentAt x)
    (h : (vertical x).mkQ a = (vertical x).mkQ b) :
    ∃ c : ℂ, a.val = b.val + c • eulerVector x.coord := by
  have hh := (Submodule.Quotient.eq (vertical x)).mp h
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hh
  refine ⟨c,?_⟩
  have he : c • eulerVector x.coord = a.val - b.val := congrArg Subtype.val hc
  rw [he,add_sub_cancel]

abbrev Arg (n : ℕ) := {i : Coord n // i ≠ eulerRow n ∧ i ≠ normalRow n}

theorem args_card (hn : 2 ≤ n) : Fintype.card (Arg n) = n := by
  unfold Arg
  rw [Fintype.card_subtype]
  have h : Finset.univ.filter (fun i => i ≠ eulerRow n ∧ i ≠ normalRow n) =
      Finset.univ \ ({eulerRow n,normalRow n} : Finset (Coord n)) := by
    ext j; simp
  rw [h,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
    coord_size hn, Finset.card_pair (rows_ne n)]
  omega

variable {x y : Cone n} {f : Coord n → ℂˣ} {c : ℂˣ}

noncomputable def tangentPush (hf : Homogeneous f c) (hy : y.coord = translate f x.coord) :
    tangentAt x →ₗ[ℂ] tangentAt y :=
  ((linearTranslate f).toLinearMap.comp (tangentAt x).subtype).codRestrict
    (tangentAt y) (by
      intro v
      have hv : differential x.coord v.val = 0 := v.property
      change differential y.coord (translate f v.val) = 0
      rw [hy,hf.derivative,hv,mul_zero]
    )

theorem tangentPush_euler (hf : Homogeneous f c) (hy : y.coord = translate f x.coord) :
    tangentPush hf hy (eulerTangent x) = eulerTangent y := by
  apply Subtype.ext
  change translate f (eulerVector x.coord) = eulerVector y.coord
  rw [hy,euler_translate]

noncomputable def projectivePush (hf : Homogeneous f c)
    (hy : y.coord = translate f x.coord) :
    ProjectiveTangent x →ₗ[ℂ] ProjectiveTangent y :=
  (vertical x).mapQ (vertical y) (tangentPush hf hy) (by
    intro v hv
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [Submodule.mem_comap,map_smul,tangentPush_euler]
    exact Submodule.mem_span_singleton.mpr ⟨a,rfl⟩
  )

theorem projectivePush_mk (hf : Homogeneous f c) (hy : y.coord = translate f x.coord)
    (v : tangentAt x) :
    projectivePush hf hy ((vertical x).mkQ v) = (vertical y).mkQ (tangentPush hf hy v) := rfl

theorem projected_lift (hf : Homogeneous f c) (hy : y.coord = translate f x.coord)
    (v : ProjectiveTangent x) :
    ∃ t : ℂ, (tangentLift y (projectivePush hf hy v)).val =
      translate f (tangentLift x v).val + t • eulerVector y.coord := by
  apply tangent_lifts _ (tangentPush hf hy (tangentLift x v))
  rw [tangentLift_right,← projectivePush_mk,tangentLift_right]

end MirrorPeriods.Index
