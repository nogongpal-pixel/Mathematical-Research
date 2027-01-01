/-
Model ID: GPT-6 (exact ID unavailable)
The dual torus action on binary forms and the determinant on inertia invariants.
-/
import Tate
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section
namespace BKN.Five.Binary
open Matrix

abbrev Forms := MvPolynomial (Fin 2) ℂ
abbrev Index (r : ℕ) := Fin (2*r+1)
abbrev Slots := Index 1 ⊕ Index 2

/-- Torus representative diag(Y,1) acting in det^(-r) ⊗ Sym^(2r),
with the additional central factor X. -/
def substitute (r : ℕ) (X Y : ℂ) (p : Forms) : Forms :=
  (X * (Y^r)⁻¹) • MvPolynomial.aeval
    (fun i : Fin 2 => if i = 0 then MvPolynomial.C Y * MvPolynomial.X 0
      else MvPolynomial.X 1) p

def exponent (r : ℕ) (j : Index r) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (2*r-j.val) + Finsupp.single 1 j.val

def form (r : ℕ) (v : Index r → ℂ) : Forms :=
  ∑ j, MvPolynomial.monomial (exponent r j) (v j)

/-- The two blocks are read off from substitution on the basis vectors. -/
def eigen (r : ℕ) (X Y : ℂ) (j : Index r) : ℂ :=
  MvPolynomial.coeff (exponent r j)
    (substitute r X Y (MvPolynomial.monomial (exponent r j) 1))

def frobenius (X Y Z : ℂ) : Matrix Slots Slots ℂ :=
  Matrix.diagonal (Sum.elim (eigen 1 X Y) (eigen 2 X Z))

def unitTrivial (ω : UnitDatum) : Prop :=
  ∀ u : Fˣ, ‖(u:F)‖ = 1 → ω u = 1

open Classical in
def projection (ω : UnitDatum) : Matrix Slots Slots ℂ :=
  if unitTrivial ω then 1 else 0

open Classical in
def projected {α β : Type} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
    (f : α → ℂ) (g : β → ℂ) (P : Prop) : ℂ :=
  (1 - Matrix.diagonal (Sum.elim f g) * (if P then 1 else 0)).det

def determinant (ω : UnitDatum) (X Y Z : ℂ) : ℂ :=
  projected (eigen 1 X Y) (eigen 2 X Z) (unitTrivial ω)

lemma sub_monomial (r : ℕ) (X Y : ℂ) (hY : Y ≠ 0) (j : Index r) (c : ℂ) :
    substitute r X Y (MvPolynomial.monomial (exponent r j) c) =
      MvPolynomial.monomial (exponent r j) (X * Y^((r:ℤ) - j.val) * c) := by
  rw [substitute, MvPolynomial.aeval_monomial, MvPolynomial.smul_eq_C_mul, MvPolynomial.monomial_eq,
    Finsupp.prod_pow, Finsupp.prod_pow, Fin.prod_univ_two, Fin.prod_univ_two]
  have he : Y^((r:ℤ)-j.val) = Y^(2*r-j.val) * (Y^r)⁻¹ := by
    rw [show (r:ℤ)-j.val = ((2*r-j.val:ℕ):ℤ) - r by omega, zpow_sub₀ hY,
      zpow_natCast, zpow_natCast, div_eq_mul_inv]
  simp [he, exponent, MvPolynomial.algebraMap_eq, mul_pow, mul_comm,
    mul_assoc, mul_left_comm]

theorem eigen_eq (r : ℕ) (X Y : ℂ) (hY : Y ≠ 0) (j : Index r) :
    eigen r X Y j = X * Y^((r:ℤ) - j.val) := by
  simp only [eigen, sub_monomial r X Y hY, MvPolynomial.coeff_monomial, if_true, mul_one]

lemma prod_even (r : ℕ) (f : ℤ → ℂ) :
    ((evenWeights r).map f).prod = ∏ j : Index r, f ((r:ℤ) - j.val) := by
  simp only [evenWeights, bind_pure_comp, List.map_eq_map, List.map_map]
  rw [← List.prod_toFinset _ List.nodup_range, List.toFinset_range, Finset.prod_range]
  rfl

open Classical in
lemma tate_eval {ω : UnitDatum} (hω : AllowedDatum ω)
    (X Y Z : ℂ) (m n : ℤ) :
    tateInverse (onWeight ω X Y Z m n) =
      if unitTrivial ω then 1 - X * Y^m * Z^n else 1 := by
  have he (u : Fˣ) (hu : ‖(u:F)‖ = 1) : onWeight ω X Y Z m n u = 1 ↔ ω u = 1 := by
    simp only [onWeight, Padic.valuation_zpow, (zdegree u).symm.trans (unitDegree u hu),
      mul_zero, zpow_zero, mul_one, Units.val_eq_one]
  have hu : (∀ u : Fˣ, ‖(u:F)‖ = 1 → onWeight ω X Y Z m n u = 1) ↔ unitTrivial ω :=
    ⟨fun h u k => (he u k).mp (h u k), fun h u k => (he u k).mpr (h u k)⟩
  have hv : (uniformizer:F).valuation = 1 := by
    simpa only [Nat.cast_ofNat] using (Padic.valuation_p (p := 5))
  simp only [tateInverse, hu]
  simp only [onWeight, Padic.valuation_zpow, hv, mul_one, zpow_one,
    hω.2.2, Units.val_one, one_mul]

lemma diag_det {α β : Type} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
    (f : α → ℂ) (g : β → ℂ) :
    (1 - Matrix.diagonal (Sum.elim f g)).det = (∏ a, (1 - f a)) * ∏ b, (1 - g b) := by
  rw [← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.det_diagonal,
      Fintype.prod_sum_type]
  rfl

open Classical in
lemma proj_det {α β : Type} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
    (f : α → ℂ) (g : β → ℂ) (P : Prop) :
    projected f g P =
      if P then (∏ a, (1 - f a)) * ∏ b, (1 - g b) else 1 := by
  by_cases h : P <;> simp only [projected, h, if_true, if_false, mul_one, mul_zero, sub_zero, det_one, diag_det]

theorem determinant_eq_tate {ω : UnitDatum} (hω : AllowedDatum ω)
    (X Y Z : ℂ) (hY : Y ≠ 0) (hZ : Z ≠ 0) :
    determinant ω X Y Z = tateProduct ω X Y Z := by
  rw [determinant, proj_det]
  by_cases h : unitTrivial ω <;>
    simp only [h, if_true, if_false, tateProduct, prod_even, tate_eval hω,
      zpow_zero, mul_one, eigen_eq 1 X Y hY, eigen_eq 2 X Z hZ, Finset.prod_const_one]

/-- The diagonal coefficients computed above describe the whole action. -/
theorem substitute_form (r : ℕ) (X Y : ℂ) (hY : Y ≠ 0) (v : Index r → ℂ) :
    substitute r X Y (form r v) = form r (fun j => eigen r X Y j * v j) := by
  have expand (p : Index r → Forms) :
      substitute r X Y (∑ j, p j) = ∑ j, substitute r X Y (p j) := by
    simp only [substitute, map_sum, Finset.smul_sum]
  simp only [form, expand, sub_monomial r X Y hY, eigen_eq r X Y hY]

lemma exp_zero (r : ℕ) (j : Index r) : exponent r j 0 = 2*r-j.val := by
  simp [exponent]

lemma exp_one (r : ℕ) (j : Index r) : exponent r j 1 = j.val := by
  simp [exponent]

lemma exp_injective (r : ℕ) : Function.Injective (exponent r) := by
  intro i j h
  apply Fin.ext
  simpa only [exp_one] using congrArg (fun d : Fin 2 →₀ ℕ => d 1) h

theorem coeff_form (r : ℕ) (v : Index r → ℂ) (j : Index r) :
    MvPolynomial.coeff (exponent r j) (form r v) = v j := by
  simp [form, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, (exp_injective r).eq_iff]

theorem form_injective (r : ℕ) : Function.Injective (form r) := by
  intro v w h
  funext j
  rw [← coeff_form r v j, h, coeff_form]

/-- Binary homogeneous forms of degree 2r, defined by coefficient support. -/
def homogeneous (r : ℕ) : Submodule ℂ Forms where
  carrier := {p | ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 ≠ 2*r → MvPolynomial.coeff d p = 0}
  zero_mem' _ _ := MvPolynomial.coeff_zero _
  add_mem' {p q} hp hq d hd := by rw [MvPolynomial.coeff_add, hp d hd, hq d hd, add_zero]
  smul_mem' a p hp d hd := by rw [MvPolynomial.coeff_smul, hp d hd, smul_zero]

lemma form_mem (r : ℕ) (v : Index r → ℂ) : form r v ∈ homogeneous r := by
  intro d hd
  rw [form, MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [MvPolynomial.coeff_monomial, if_neg]
  rintro rfl
  rw [exp_zero, exp_one] at hd
  omega

lemma exp_exists (r : ℕ) {d : Fin 2 →₀ ℕ} (hd : d 0 + d 1 = 2*r) :
    ∃ j, exponent r j = d := by
  refine ⟨⟨d 1,by omega⟩,?_⟩
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [exp_zero]
    dsimp
    omega
  · have he : i = 0 := Subsingleton.elim _ _
    subst i
    exact exp_one _ _

/-- In particular the monomials read off in 'eigen' form a complete basis. -/
def coordinates (r : ℕ) : homogeneous r ≃ₗ[ℂ] (Index r → ℂ) where
  toFun p j := MvPolynomial.coeff (exponent r j) p.val
  invFun v := ⟨form r v, form_mem r v⟩
  left_inv p := by
    apply Subtype.ext
    apply MvPolynomial.ext
    intro d
    by_cases hd : d 0 + d 1 = 2*r
    · obtain ⟨j,rfl⟩ := exp_exists r hd
      exact coeff_form _ _ _
    · exact (form_mem r _ d hd).trans (p.property d hd).symm
  right_inv v := funext (coeff_form r v)
  map_add' p q := by funext j; exact MvPolynomial.coeff_add _ _ _
  map_smul' a p := by funext j; exact MvPolynomial.coeff_smul _ _ _

def pairForms (v : Slots → ℂ) : Forms × Forms :=
  (form 1 (v ∘ Sum.inl), form 2 (v ∘ Sum.inr))

/-- The eight-dimensional matrix acts by the two polynomial substitutions. -/
theorem frobenius_action (X Y Z : ℂ) (hY : Y ≠ 0) (hZ : Z ≠ 0) (v : Slots → ℂ) :
    pairForms (frobenius X Y Z *ᵥ v) =
      (substitute 1 X Y (pairForms v).1, substitute 2 X Z (pairForms v).2) := by
  simp only [pairForms, frobenius, Function.comp_def, Matrix.mulVec_diagonal,
    Sum.elim_inl, Sum.elim_inr, substitute_form 1 X Y hY, substitute_form 2 X Z hZ]

/-- The fixed space of the projector is exactly the invariant space for units. -/
theorem projection_fixed (ω : UnitDatum) (v : Slots → ℂ) :
    projection ω *ᵥ v = v ↔ ∀ u : Fˣ, ‖(u:F)‖ = 1 → (ω u:ℂ) • v = v := by
  classical
  by_cases h : unitTrivial ω
  · rw [projection, if_pos h, Matrix.one_mulVec]
    refine ⟨fun _ u hu => ?_, fun _ => rfl⟩
    rw [h u hu, Units.val_one, one_smul]
  rw [projection, if_neg h, Matrix.zero_mulVec]
  constructor
  · intro he u _
    rw [← he, smul_zero]
  · intro he
    unfold unitTrivial at h
    push_neg at h
    obtain ⟨u,hu,hne⟩ := h
    have hn : (ω u : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (mt Units.val_eq_one.mp hne)
    funext i
    have he' : (ω u : ℂ) * v i = v i := congrFun (he u hu) i
    have hz : ((ω u : ℂ) - 1) * v i = 0 := by rw [sub_mul, one_mul, he', sub_self]
    exact ((mul_eq_zero.mp hz).resolve_left hn).symm

theorem matrix_eq_tate {ω : UnitDatum} (hω : AllowedDatum ω)
    (X Y Z : ℂ) (hY : Y ≠ 0) (hZ : Z ≠ 0) :
    (1 - frobenius X Y Z * projection ω).det = tateProduct ω X Y Z :=
  by
    rw [← determinant_eq_tate hω X Y Z hY hZ]
    unfold determinant projected
    apply congrArg Matrix.det
    unfold frobenius projection
    rfl

end BKN.Five.Binary

#print axioms BKN.Five.Binary.coordinates
#print axioms BKN.Five.Binary.form_injective
#print axioms BKN.Five.Binary.eigen_eq
#print axioms BKN.Five.Binary.frobenius_action
#print axioms BKN.Five.Binary.projection_fixed
#print axioms BKN.Five.Binary.matrix_eq_tate
