/-
Model ID: GPT-6 (exact ID unavailable)
The split torus parameter on the reciprocity side. Units represent inertia
and 5 represents geometric Frobenius. We take the determinant of the
endomorphism on the invariant subspace itself.
-/
import Projective
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.SchurComplement

noncomputable section
namespace BKN.Five.Artin
open Binary HY
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

theorem det_exchange {U V : Type} [AddCommGroup U] [AddCommGroup V]
    [Module ℂ U] [Module ℂ V] [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (f : V →ₗ[ℂ] U) (g : U →ₗ[ℂ] V) :
    LinearMap.det (1 - f.comp g) = LinearMap.det (1 - g.comp f) := by
  let u := Module.finBasis ℂ U
  let v := Module.finBasis ℂ V
  rw [← LinearMap.det_toMatrix u, ← LinearMap.det_toMatrix v, map_sub, map_sub,
    LinearMap.toMatrix_one, LinearMap.toMatrix_one, LinearMap.toMatrix_comp u v u,
    LinearMap.toMatrix_comp v u v, Matrix.det_one_sub_mul_comm]

lemma diag_mult (τ : Datum) (a b : Fˣ) :
    diagonalValues τ (a*b) = diagonalValues τ a * diagonalValues τ b := by
  simp only [diagonalValues, Prod.mk_mul_mk, ← map_mul]
  simp

lemma diag_one (τ : Datum) : diagonalValues τ 1 = 1 :=
  Prod.ext (map_one τ) (Prod.ext (map_one τ) (map_one τ))

def parameter (τ : Datum) (q : Parameter) : Fˣ →* Dual where
  toFun a := dualTorus (diagonalValues τ a * q^(a:F).valuation)
  map_one' := by simp [diag_one]
  map_mul' a b := by
    simp only [Units.val_mul, Padic.valuation_mul a.ne_zero b.ne_zero, zpow_add, diag_mult,
      mul_mul_mul_comm (diagonalValues τ a) (diagonalValues τ b), map_mul]

abbrev V := Binary.Space

def actionOf (τ : Datum) (q : Parameter) : Fˣ →* Module.End ℂ V :=
  representation.comp (parameter τ q)

lemma action_unit (τ : Datum) (q : Parameter) (u : Fˣ) (hu : ‖(u:F)‖ = 1) :
    actionOf τ q u = representation (dualTorus (diagonalValues τ u)) := by
  simp only [actionOf, parameter, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk,
    (zdegree u).symm.trans (unitDegree u hu), zpow_zero, mul_one]

lemma action_uniformizer (τ : Datum) (q : Parameter) :
    actionOf τ q uniformizer = representation (dualTorus (diagonalValues τ uniformizer * q)) := by
  have h : (uniformizer:F).valuation = 1 := by
    simpa only [Nat.cast_ofNat] using (Padic.valuation_p (p := 5))
  simp only [actionOf, parameter, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk,
    h, zpow_one]

def invariants (τ : Datum) (q : Parameter) : Submodule ℂ V where
  carrier := {p | ∀ u : Fˣ, ‖(u:F)‖ = 1 → actionOf τ q u p = p}
  zero_mem' _ _ := map_zero _
  add_mem' hp hs u hu := (map_add _ _ _).trans (congrArg₂ (· + ·) (hp u hu) (hs u hu))
  smul_mem' a _ hp u hu := (map_smul _ _ _).trans (congrArg (a • ·) (hp u hu))

theorem stable (τ : Datum) (q : Parameter) (a : Fˣ) (p : V) (hp : p ∈ invariants τ q) :
    actionOf τ q a p ∈ invariants τ q := by
  intro u hu
  change ((actionOf τ q u * actionOf τ q a) : Module.End ℂ V) p = _
  rw [← map_mul, mul_comm u, map_mul, Module.End.mul_apply, hp u hu]

def fr (τ : Datum) (q : Parameter) : Module.End ℂ (invariants τ q) :=
  (actionOf τ q uniformizer).restrict (stable τ q uniformizer)

def euler {U : Type} [AddCommGroup U] [Module ℂ U] (g : Module.End ℂ U) :=
  LinearMap.det (1 - g)

def inverseL (τ : Datum) (q : Parameter) : ℂ := euler (U:=invariants τ q) (fr τ q)

open scoped Matrix

lemma compress {ι U : Type} [Fintype ι] [DecidableEq ι]
    [AddCommGroup U] [Module ℂ U]
    (i : U →ₗ[ℂ] (ι → ℂ)) (p : (ι → ℂ) →ₗ[ℂ] U) (g : Module.End ℂ U)
    (M P : Matrix ι ι ℂ)
    (split : ∀ v, p (i v) = v)
    (hM : ∀ v, i (g v) = M *ᵥ i v)
    (hP : ∀ w, i (p w) = P *ᵥ w) :
    euler g = (1 - M * P).det := by
  letI : FiniteDimensional ℂ U := FiniteDimensional.of_injective i
    (Function.LeftInverse.injective (g:=p) split)
  have left : p.comp (i.comp g) = g := LinearMap.ext fun x => split (g x)
  have right : (i.comp g).comp p = Matrix.toLin' (M * P) :=
    LinearMap.ext fun w =>
      (hM (p w)).trans ((congrArg (M.mulVec) (hP w)).trans (Matrix.mulVec_mulVec w M P))
  have h := det_exchange p (i.comp g)
  rw [left, right] at h
  have hOne : (1 : Module.End ℂ (ι → ℂ)) = Matrix.toLin' 1 := Matrix.toLin'_one.symm
  rw [hOne, ← map_sub, LinearMap.det_toLin'] at h
  exact h

abbrev Coords := Slots → ℂ

lemma equivariant (q : Parameter) (w : V) :
    basisMap.symm (representation (dualTorus q) w) = action q *ᵥ basisMap.symm w :=
  ((LinearMap.toMatrix'_mulVec (basisMap.symm.conj (representation (dualTorus q)))
      (basisMap.symm w)).trans
    ((LinearEquiv.conj_apply_apply basisMap.symm _ _).trans
      (congrArg (fun v => basisMap.symm (representation (dualTorus q) v))
        (basisMap.apply_symm_apply w)))).symm.trans
    (congrArg (fun M => M *ᵥ basisMap.symm w) (matrix_torus q))

lemma diagonal_action (q : Parameter) (w : Coords) (i : Slots) :
    (action q *ᵥ w) i = action q i i * w i := by
  unfold action Binary.frobenius
  rw [Matrix.mulVec_diagonal, Matrix.diagonal_apply_eq]

lemma fixed_iff (τ : Datum) (q : Parameter) (p : V) :
    p ∈ invariants τ q ↔ ∀ i, basisMap.symm p i ≠ 0 → invariantLine τ i := by
  constructor
  intro hp i hi u hu
  have he := congrArg (fun w => basisMap.symm w i) (hp u hu)
  simp only [action_unit _ _ _ hu, equivariant, diagonal_action] at he
  exact mul_right_cancel₀ hi (he.trans (one_mul _).symm)
  intro h u hu
  apply basisMap.symm.injective
  funext i
  rw [action_unit _ _ _ hu, equivariant, diagonal_action]
  by_cases hi : basisMap.symm p i = 0
  · rw [hi, mul_zero]
  rw [h i hi u hu, one_mul]

open Classical in
def selector (τ : Datum) : Matrix Slots Slots ℂ :=
  Matrix.diagonal (fun i => if invariantLine τ i then (1:ℂ) else 0)

lemma projected_mem (τ : Datum) (q : Parameter) (w : Coords) :
    basisMap (selector τ *ᵥ w) ∈ invariants τ q := by
  rw [fixed_iff, LinearEquiv.symm_apply_apply]
  intro i hi
  by_contra h
  apply hi
  simp [selector, Matrix.mulVec_diagonal, h]

def incl (τ : Datum) (q : Parameter) : invariants τ q →ₗ[ℂ] Coords :=
  basisMap.symm.toLinearMap.comp (invariants τ q).subtype

def proj (τ : Datum) (q : Parameter) : Coords →ₗ[ℂ] invariants τ q :=
  (basisMap.toLinearMap.comp (Matrix.toLin' (selector τ))).codRestrict (invariants τ q)
    (projected_mem τ q)

theorem split (τ : Datum) (q : Parameter) (p : invariants τ q) :
    proj τ q (incl τ q p) = p := by
  apply Subtype.ext
  change basisMap (selector τ *ᵥ basisMap.symm p.val) = p.val
  apply basisMap.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  funext i
  by_cases h : basisMap.symm p.val i = 0
  · simp [selector, Matrix.mulVec_diagonal, h]
  simp [selector, Matrix.mulVec_diagonal, (fixed_iff τ q p.val).mp p.property i h]

theorem frobenius_incl (τ : Datum) (q : Parameter) (p : invariants τ q) :
    incl τ q (fr τ q p) = action (diagonalValues τ uniformizer * q) *ᵥ incl τ q p := by
  change basisMap.symm (actionOf τ q uniformizer p.val) = _
  rw [action_uniformizer, equivariant]
  rfl

theorem proj_incl (τ : Datum) (q : Parameter) (w : Coords) :
    incl τ q (proj τ q w) = selector τ *ᵥ w :=
  basisMap.symm_apply_apply _

open Classical in
lemma compress_blocks {α β U : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [AddCommGroup U] [Module ℂ U] (i : U →ₗ[ℂ] (α ⊕ β → ℂ)) (p : (α ⊕ β → ℂ) →ₗ[ℂ] U)
    (g : Module.End ℂ U) (a : α → ℂ) (b : β → ℂ) (c : α ⊕ β → Prop)
    (hs : ∀ v, p (i v) = v)
    (hM : ∀ v, i (g v) = Matrix.diagonal (Sum.elim a b) *ᵥ i v)
    (hP : ∀ w, i (p w) = Matrix.diagonal (fun k => if c k then (1:ℂ) else 0) *ᵥ w) :
    euler g = eulerBlocks a b c :=
  compress i p g (Matrix.diagonal (Sum.elim a b))
    (Matrix.diagonal (fun k => if c k then (1:ℂ) else 0)) hs hM hP

theorem actual_inverse (τ : Datum) (q : Parameter) :
    inverseL τ q = inverseFactor τ q := by
  unfold inverseL inverseFactor
  dsimp only
  have h := compress_blocks (α:=Index 1) (β:=Index 2) (U:=invariants τ q)
    (incl τ q) (proj τ q) (fr τ q)
    (eigen 1 (diagonalValues τ uniformizer * q).1 (diagonalValues τ uniformizer * q).2.1)
    (eigen 2 (diagonalValues τ uniformizer * q).1 (diagonalValues τ uniformizer * q).2.2)
    (invariantLine τ) (split τ q) (frobenius_incl τ q) (proj_incl τ q)
  exact h

open Highest Filter Topology
/-- The detector uses the determinant on the invariant space of the full
eight-dimensional representation of the dual group. -/
theorem obstruction :
    (∀ x : ℂˣ, ∀ p : Binary.Space, representation (x,1,1) p = (x:ℂ) • p) ∧
    Module.finrank ℂ Binary.Space = 8 ∧
    HasCompactSupport test ∧ (∀ p, ∀ᶠ q in 𝓝 p, test q = test p) ∧
    ∀ χ : Character, SmoothTwist χ →
      ¬ (S1 (twist χ (test ∘ matrixPoint)) ∧ S2 inverseL (twist χ (test ∘ matrixPoint))) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hc,hl,h⟩ := Highest.matrix_counterexample
  rw [show inverseL = inverseFactor from funext fun τ => funext (actual_inverse τ)]
  exact ⟨degree_one, Binary.size, hc, hl, h⟩

end BKN.Five.Artin
#print axioms BKN.Five.Artin.det_exchange
#print axioms BKN.Five.Artin.action_unit
#print axioms BKN.Five.Artin.action_uniformizer
#print axioms BKN.Five.Artin.stable
#print axioms BKN.Five.Artin.fixed_iff
#print axioms BKN.Five.Artin.split
#print axioms BKN.Five.Artin.actual_inverse
#print axioms BKN.Five.Artin.obstruction
