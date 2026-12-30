import K3.Injective
import K3.FoldContact

/-! The actual limiting correspondence on the tetrahedron is the graph of
a measure-preserving involution, including at the six midpoints. -/
noncomputable section
open Posture MeasureTheory Filter Set
namespace K3
open Convergence K3.Localization

theorem unique_on_face : FoldContact.SameFace :=
  fun ha hb hi hj => same_face_unique ha hb hi hj

def mirror : Boundary ≃ₜ Boundary := FoldContact.homeo unique_on_face

theorem contact_graph (x y : Boundary) : (x,y) ∈ contact ↔ mirror x = y :=
  FoldContact.contact_iff unique_on_face x y

theorem contact_unique {x a b : Boundary} (ha : (x,a) ∈ contact) (hb : (x,b) ∈ contact) :
    a = b := FoldContact.unique unique_on_face ha hb

theorem mirror_preserves : MeasurePreserving mirror μ μ :=
  FoldContact.measure_preserving unique_on_face

theorem mirror_involutive : Function.Involutive mirror :=
  FoldContact.homeo_involutive unique_on_face

theorem mirror_smul (σ : Equiv.Perm (Fin 4)) (x : Boundary) :
    mirror (σ • x) = σ • mirror x :=
  FoldContact.homeo_smul unique_on_face σ x

theorem mirror_mid (n : ℕ) : mirror (site (mid n)) = opposite :=
  (contact_graph _ _).mp (mid_contact n)

theorem mirror_center (r : ℕ) : mirror (site (center r)) = SimplexBoundary.vertex 3 :=
  (contact_graph _ _).mp (center_contact r)

theorem mirror_zero (x : Boundary) (i : Fin 4) :
    mirror x i = 0 ↔ ∀ j, x j ≤ x i :=
  FoldContact.zero_iff_max unique_on_face ((contact_graph x _).mpr rfl) i

theorem mirror_order (x : Boundary) (i j : Fin 4) :
    mirror x j < mirror x i ↔ x i < x j := by
  have h : (x,mirror x) ∈ contact := (contact_graph _ _).mpr rfl
  exact ⟨FoldContact.strict_order unique_on_face (contact_symm h),
    FoldContact.strict_order unique_on_face h⟩

theorem mirror_eq (x : Boundary) (i j : Fin 4) :
    mirror x i = mirror x j ↔ x i = x j := by
  simp only [le_antisymm_iff, ← not_lt, mirror_order]
  exact and_comm

end K3
