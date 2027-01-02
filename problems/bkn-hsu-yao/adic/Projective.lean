/-
Model ID: GPT-6 (exact ID unavailable)
The even symmetric powers twisted by the inverse determinant descend to PGL₂.
-/
import Closure
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.GroupTheory.QuotientGroup.Basic

noncomputable section
namespace BKN.Five.Binary
open Matrix MvPolynomial
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

abbrev Square := Matrix (Fin 2) (Fin 2) ℂ
abbrev GLTwo := Matrix.GeneralLinearGroup (Fin 2) ℂ
abbrev PGLTwo := GLTwo ⧸ Subgroup.center GLTwo

def variableMap (A : Square) (i : Fin 2) : Forms :=
  ∑ j, C (A j i) * X j

def actPoly (A : Square) : Forms →ₐ[ℂ] Forms :=
  aeval (variableMap A)

lemma actPoly_mul (A B : Square) : actPoly (A * B) = (actPoly A).comp (actPoly B) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [actPoly, AlgHom.comp_apply, aeval_X, variableMap, Matrix.mul_apply, map_sum, map_mul,
    aeval_C, MvPolynomial.algebraMap_eq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_comm, mul_left_comm]

lemma actPoly_one : actPoly 1 = AlgHom.id ℂ Forms :=
  MvPolynomial.algHom_ext fun i => by simp [actPoly, variableMap, Matrix.one_apply]

lemma degree_two (d : Fin 2 →₀ ℕ) : d.degree = d 0 + d 1 :=
  (Finsupp.degree_eq_sum d).trans (Fin.sum_univ_two d)

lemma homogeneous_iff (r : ℕ) (p : Forms) :
    p ∈ homogeneous r ↔ p.IsHomogeneous (2*r) := by
  constructor
  · exact fun hp d hd => ((congrFun (Finsupp.degree_eq_weight_one (σ:=Fin 2) (R:=ℕ)) d).symm.trans
      (degree_two d)).trans (of_not_not fun h => hd (hp d h))
  intro hp d hd
  exact hp.coeff_eq_zero fun h => hd ((degree_two d).symm.trans h)

lemma homogeneous_variable (A : Square) (i : Fin 2) :
    (variableMap A i).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun j _ =>
    (isHomogeneous_C _ (A j i)).mul (isHomogeneous_X ℂ j)

lemma map_mem (r : ℕ) (A : Square) (p : homogeneous r) :
    actPoly A p.val ∈ homogeneous r :=
  (homogeneous_iff r _).mpr ((one_mul (2*r)) ▸
    (((homogeneous_iff r p.val).mp p.property).aeval _ (homogeneous_variable A)))

def actLinear (r : ℕ) (A : Square) : Module.End ℂ (homogeneous r) where
  toFun p := ⟨actPoly A p.val,map_mem r A p⟩
  map_add' p q := Subtype.ext (map_add (actPoly A) p.val q.val)
  map_smul' a p := Subtype.ext (map_smul (actPoly A) a p.val)

lemma actLinear_mul (r : ℕ) (A B : Square) :
    actLinear r (A * B) = actLinear r A * actLinear r B :=
  LinearMap.ext fun p => Subtype.ext
    (congrArg (fun g : Forms →ₐ[ℂ] Forms => g p.val) (actPoly_mul A B))

lemma actLinear_one (r : ℕ) : actLinear r 1 = 1 :=
  LinearMap.ext fun p => Subtype.ext
    (congrArg (fun g : Forms →ₐ[ℂ] Forms => g p.val) actPoly_one)

def glRep (r : ℕ) : GLTwo →* Module.End ℂ (homogeneous r) where
  toFun A := (A.val.det ^ r)⁻¹ • actLinear r A.val
  map_one' := by simp only [Units.val_one, det_one, one_pow, inv_one, one_smul, actLinear_one]
  map_mul' A B := by simp only [Units.val_mul, det_mul, mul_pow, mul_inv, actLinear_mul,
    smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]


lemma scale_var (a : ℂ) (i : Fin 2) :
    variableMap (Matrix.scalar _ a) i = C a * X i := by
  simp only [variableMap, Matrix.scalar_apply, Matrix.diagonal_apply, apply_ite C,
    map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma scale_mono (a c : ℂ) (d : Fin 2 →₀ ℕ) :
    actPoly (Matrix.scalar _ a) (MvPolynomial.monomial d c) =
      a^(d 0 + d 1) • MvPolynomial.monomial d c := by
  rw [actPoly, aeval_monomial, MvPolynomial.smul_eq_C_mul, MvPolynomial.monomial_eq, Finsupp.prod_pow,
    Finsupp.prod_pow, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [scale_var, MvPolynomial.algebraMap_eq, mul_pow, pow_add, map_mul, map_pow,
    mul_comm, mul_left_comm, mul_assoc]

lemma scale_poly (r : ℕ) (a : ℂ) (p : homogeneous r) :
    actPoly (Matrix.scalar _ a) p.val = a^(2*r) • p.val := by
  obtain ⟨v,rfl⟩ := (coordinates r).symm.surjective p
  change actPoly _ (form r v) = a^(2*r) • form r v
  simp only [form, map_sum, scale_mono, exp_zero, exp_one, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Nat.sub_add_cancel (show j.val ≤ 2*r by omega)]

lemma kills_center (r : ℕ) :
    Subgroup.center GLTwo ≤ (glRep r).ker := by
  rw [GeneralLinearGroup.center_eq_range_units]
  rintro A ⟨a,rfl⟩
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  change (((Matrix.scalar (Fin 2) (a:ℂ)).det)^r)⁻¹ • actPoly (Matrix.scalar _ (a:ℂ)) p.val =
    p.val
  rw [scale_poly, Matrix.scalar_apply, det_diagonal, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← pow_mul, inv_smul_smul₀ (pow_ne_zero _ a.ne_zero)]

/-- On a degree-2r binary form the formula is det(A)^(-r) Sym^(2r)(A).
The calculation of the kernel on scalar matrices gives genuine descent. -/
def pglRep (r : ℕ) : PGLTwo →* Module.End ℂ (homogeneous r) :=
  QuotientGroup.lift _ (glRep r) (kills_center r)

theorem pgl_formula (r : ℕ) (A : GLTwo) (p : homogeneous r) :
    (pglRep r (QuotientGroup.mk A) p).val =
      (A.val.det ^ r)⁻¹ • MvPolynomial.aeval (variableMap A.val) p.val := rfl

def grid (Y : ℂ) : Square := Matrix.diagonal (fun i => if i = 0 then Y else 1)
lemma grid_det (Y : ℂ) : (grid Y).det = Y := by simp [grid, det_diagonal]

def representative (Y : ℂˣ) : GLTwo :=
  GeneralLinearGroup.mkOfDetNeZero (grid Y) ((grid_det _).symm ▸ Y.ne_zero)

lemma grid_mul (Y Z : ℂ) : grid (Y * Z) = grid Y * grid Z := by
  simp [grid, diagonal_mul_diagonal]

def diagonalRep : ℂˣ →* GLTwo where
  toFun := representative
  map_one' := Units.ext (show grid (1:ℂ) = 1 from by simp [grid])
  map_mul' Y Z := Units.ext (grid_mul Y Z)

def adjointTorus : ℂˣ →* PGLTwo :=
  (QuotientGroup.mk' (Subgroup.center GLTwo)).comp diagonalRep

lemma variable_grid (Y : ℂ) :
    variableMap (grid Y) =
      fun i => if i = 0 then C Y * X 0 else X 1 := by
  funext i
  fin_cases i <;> simp [grid,variableMap]

theorem pgl_torus (r : ℕ) (x : ℂ) (Y : ℂˣ) (p : homogeneous r) :
    (x • pglRep r (adjointTorus Y) p).val = substitute r x Y p.val := by
  change x • ((grid Y).det ^ r)⁻¹ • actPoly (grid Y) p.val = _
  rw [grid_det, smul_smul, actPoly, variable_grid, substitute]

abbrev Dual := ℂˣ × PGLTwo × PGLTwo
abbrev Space := homogeneous 1 × homogeneous 2

def graded (x : Dual) : Module.End ℂ Space :=
  (x.1:ℂ) • (pglRep 1 x.2.1).prodMap (pglRep 2 x.2.2)

lemma graded_mul (x y : Dual) : graded (x*y) = graded x * graded y := by
  apply LinearMap.ext
  intro p
  apply Prod.ext
  all_goals simp only [graded, Prod.fst_mul, Prod.snd_mul, Units.val_mul, map_mul,
    Module.End.mul_apply, LinearMap.smul_apply, LinearMap.prodMap_apply, Prod.smul_fst,
    Prod.smul_snd, map_smul, smul_smul, mul_comm]

lemma grade (x : ℂˣ) : graded (x,1,1) = (x:ℂ) • (1 : Module.End ℂ Space) := by
  apply LinearMap.ext
  intro p
  simp [graded]

def representation : Dual →* Module.End ℂ Space where
  toFun := graded
  map_one' := (grade 1).trans (one_smul _ _)
  map_mul' := graded_mul

theorem degree_one (x : ℂˣ) (p : Space) : representation (x,1,1) p = (x:ℂ) • p :=
  congrArg (fun f : Module.End ℂ Space => f p) (grade x)

def vector (v : Slots → ℂ) : Space :=
  ((coordinates 1).symm (v ∘ Sum.inl), (coordinates 2).symm (v ∘ Sum.inr))

def coeffMap (p : Space) : Slots → ℂ :=
  Sum.elim (coordinates 1 p.1) (coordinates 2 p.2)

lemma coeff_vec (v : Slots → ℂ) : coeffMap (vector v) = v := by
  funext i
  cases i <;> simp [coeffMap, vector]

lemma vec_coeff (p : Space) : vector (coeffMap p) = p := by
  apply Prod.ext
  all_goals simp [vector, coeffMap, Function.comp_def]

def basisMap : (Slots → ℂ) ≃ₗ[ℂ] Space where
  toFun := vector
  invFun := coeffMap
  left_inv := coeff_vec
  right_inv := vec_coeff
  map_add' v w := Prod.ext (map_add (coordinates 1).symm (v ∘ Sum.inl) (w ∘ Sum.inl))
    (map_add (coordinates 2).symm (v ∘ Sum.inr) (w ∘ Sum.inr))
  map_smul' a v := Prod.ext (map_smul (coordinates 1).symm a (v ∘ Sum.inl))
    (map_smul (coordinates 2).symm a (v ∘ Sum.inr))

def dualTorus : (ℂˣ × ℂˣ × ℂˣ) →* Dual :=
  (MonoidHom.id ℂˣ).prodMap (adjointTorus.prodMap adjointTorus)

theorem restriction (x y z : ℂˣ) (v : Slots → ℂ) :
    representation (dualTorus (x,y,z)) (basisMap v) =
      basisMap (frobenius x y z *ᵥ v) :=
  Prod.ext
    (Subtype.ext ((pgl_torus 1 x y _).trans
      (congrArg Prod.fst (frobenius_action x y z y.ne_zero z.ne_zero v)).symm))
    (Subtype.ext ((pgl_torus 2 x z _).trans
      (congrArg Prod.snd (frobenius_action x y z y.ne_zero z.ne_zero v)).symm))

def matrixAt (g : Dual) : Matrix Slots Slots ℂ :=
  LinearMap.toMatrix' (basisMap.symm.conj (representation g))

theorem matrix_torus (q : HY.Parameter) :
    matrixAt (dualTorus q) = HY.action q := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [matrixAt, LinearMap.toMatrix'_mulVec]
  change basisMap.symm (representation (dualTorus (q.1,q.2.1,q.2.2))
    (basisMap (Pi.single i 1))) = _
  rw [restriction, LinearEquiv.symm_apply_apply, HY.action]

theorem size : Module.finrank ℂ Space = 8 := by
  rw [← basisMap.finrank_eq, Module.finrank_pi]
  simp [Slots, Index]

theorem torus_eq (x y z : ℂˣ) (v : Slots → ℂ) :
    matrixAt (dualTorus (x,y,z)) *ᵥ v =
      fun i => (Sum.elim (eigen 1 x y) (eigen 2 x z) i) * v i := by
  funext i
  rw [matrix_torus, HY.action, frobenius, Matrix.mulVec_diagonal]

end BKN.Five.Binary
#print axioms BKN.Five.Binary.actPoly_mul
#print axioms BKN.Five.Binary.kills_center
#print axioms BKN.Five.Binary.pgl_formula
#print axioms BKN.Five.Binary.degree_one
#print axioms BKN.Five.Binary.size
#print axioms BKN.Five.Binary.restriction
#print axioms BKN.Five.Binary.matrix_torus
#print axioms BKN.Five.Binary.torus_eq
