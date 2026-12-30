import K3.Quadrature
import K3.Transpose
import K3.Reciprocal

/-! Self-duality of the actual uniform limit. -/
noncomputable section
open Posture
namespace K3
open Convergence K3.Localization

theorem mutual_contacts (y : Boundary) : ∃ x : Boundary, (x,y) ∈ contact ∧ (y,x) ∈ contact :=
  Transpose.both_contacts (Quadrature.converges _ Transpose.score_cont) y

theorem self_dual (y : Boundary) : dual y + limitPotential y = 2 * limitWeight :=
  Reciprocal.self_dual mutual_contacts y

theorem contact_criterion (x y : Boundary) : (x,y) ∈ contact ↔
    pairing x y + limitPotential x + limitPotential y = 2 * limitWeight :=
  Reciprocal.contact_identity mutual_contacts x y

theorem contact_symm {x y : Boundary} (h : (x,y) ∈ contact) : (y,x) ∈ contact :=
  Reciprocal.contact_symm mutual_contacts h

theorem vertex_limit (i : Fin 4) : limitPotential (SimplexBoundary.vertex i) = 2 * limitWeight :=
  Reciprocal.vertex_value mutual_contacts i

theorem potential_range (x : Boundary) :
    0 ≤ limitPotential x ∧ limitPotential x ≤ 2 * limitWeight :=
  Reciprocal.potential_bounds mutual_contacts x

end K3
