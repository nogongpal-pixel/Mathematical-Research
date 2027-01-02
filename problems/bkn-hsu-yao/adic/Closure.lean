/-
Model ID: GPT-6 (exact ID unavailable)
Products on the closed image over all coefficient algebras.
-/
import Matrices
import Mathlib.LinearAlgebra.Basis.VectorSpace

noncomputable section
namespace BKN.Five.Highest
open Matrix Standard Topology
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

variable {R : Type*} [CommRing R] [Algebra F R]

def V (T : Table R) : RingKey →ₐ[F] R := MvPolynomial.aeval (read T)

def OnImage (T : Table R) : Prop := ∀ f, present f = 0 → V T f = 0



variable {I : Type*} [Fintype I]

/-- Descend a relation with coefficients in any algebra by separating its
finitely many scalar components in a vector-space basis. -/
theorem extend_sum {T : Table R} (ht : OnImage T) (c : I → R) (p : I → RingKey)
    (h : ∀ g : G, ∑ i, c i * algebraMap F R (V (omega g) (p i)) = 0) :
    ∑ i, c i * V T (p i) = 0 := by
  classical
  let b := Module.Free.chooseBasis F R
  let s := Finset.univ.biUnion (fun i => (b.repr (c i)).support)
  have decomp (i : I) : (∑ j ∈ s, b.coord j (c i) • b j) = c i := by
    have hs : (b.repr (c i)).support ⊆ s := Finset.subset_biUnion_of_mem
      (fun j => (b.repr (c j)).support) (Finset.mem_univ i)
    have hb := b.linearCombination_repr (c i)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hs _ (by simp)] at hb
    exact hb
  let q (j) : RingKey := ∑ i, MvPolynomial.C (b.coord j (c i)) * p i
  have hq (j) : V T (q j) = 0 := by
    apply ht
    rw [ker_group]
    intro g
    have hc := congrArg (b.coord j) (h g)
    simp only [mul_comm (c _) (algebraMap F R _),← Algebra.smul_def, map_sum, map_smul, smul_eq_mul, map_zero] at hc
    simpa only [q,V,map_sum,map_mul,MvPolynomial.aeval_C,Algebra.algebraMap_self_apply,mul_comm] using hc
  suffices ∑ j ∈ s, b j * V T (q j) = ∑ i, c i * V T (p i) by simpa [hq] using this.symm
  simp only [q,V,map_sum,map_mul,MvPolynomial.aeval_C,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [← decomp i,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Algebra.smul_def]
  ac_rfl

def SplitSum (R : Type*) [CommRing R] [Algebra F R] (f : RingKey) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (p q : J → RingKey),
    ∀ x y : Table R, V (x*y) f = ∑ i, V x (p i) * V y (q i)

lemma split_sum (f : RingKey) : SplitSum R f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨Unit,inferInstance,(fun _ => MvPolynomial.C a),fun _ => 1,?_⟩
    simp [V]
  | add f g e h =>
    obtain ⟨J,_,p,q,he⟩ := e
    obtain ⟨J',_,p',q',hg⟩ := h
    refine ⟨J ⊕ J',inferInstance,Sum.elim p p',Sum.elim q q',?_⟩
    intro x y
    rw [map_add,he,hg,Fintype.sum_sum_type]
    rfl
  | mul_X f j e =>
    obtain ⟨J,_,p,q,he⟩ := e
    refine ⟨J × BasisIndex j.1,inferInstance,
      (fun i => p i.1 * MvPolynomial.X ⟨j.1,j.2.1,i.2⟩),
      (fun i => q i.1 * MvPolynomial.X ⟨j.1,i.2,j.2.2⟩),?_⟩
    intro x y
    rw [map_mul,he,Finset.sum_mul,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    simp only [V,map_mul,MvPolynomial.aeval_X,read,Pi.mul_apply,Matrix.mul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ac_rfl

def base (R : Type*) [CommRing R] [Algebra F R] (T : Table F) : Table R :=
  fun i => (T i).map (algebraMap F R)

lemma base_mul (x y : Table F) : base R (x*y) = base R x * base R y := by
  funext i
  exact Matrix.map_mul

lemma base_eval (T : Table F) (p : RingKey) :
    V (base R T) p = algebraMap F R (V T p) := by
  let f := Algebra.ofId F R
  exact (DFunLike.congr_fun (MvPolynomial.comp_aeval (read T) f) p).symm

theorem closed_mul {x y : Table R} (hx : OnImage x) (hy : OnImage y) : OnImage (x*y) := by
  intro f hf
  obtain ⟨J,_,p,q,hs⟩ := split_sum (R:=R) f
  rw [hs]
  apply extend_sum hy (fun i => V x (p i)) q
  intro h
  simp_rw [mul_comm (V x _)]
  apply extend_sum hx (fun i => algebraMap F R (V (omega h) (q i))) p
  intro g
  simp_rw [← base_eval, mul_comm (V (base R (omega h)) _)]
  rw [← hs, ← base_mul,← map_mul,base_eval]
  exact (congrArg (algebraMap F R) ((ker_group f).mp hf (g*h))).trans (map_zero _)

theorem onImage_iff (x : Table F) : OnImage x ↔ ZeroSet x :=
  ⟨fun h f hf => h f ((ker_group f).mpr hf),fun h f hf => h f ((ker_group f).mp hf)⟩

def asPoint {S : Type*} [CommRing S] (g : ProductGroup S) : Point S where
  z := g.1
  x i := g.2.1 i.1 i.2
  y i := g.2.2 i.1 i.2
  dx := (Matrix.det_fin_two _).symm.trans g.2.1.det_coe
  dy := (Matrix.det_fin_two _).symm.trans g.2.2.det_coe

theorem omega_mem {S : Type} [CommRing S] [Algebra F S] (g : ProductGroup S) :
    OnImage (omega g) :=
  fun f h => (ker_points f).mp h {R := S, p := asPoint g}

def model (S : Type) [CommRing S] [Algebra F S] : Submonoid (Table S) where
  carrier := {x | OnImage x}
  mul_mem' := closed_mul
  one_mem' := (map_one (omega (R:=S))) ▸ omega_mem (1:ProductGroup S)

def schemePoint {x : Table R} (h : OnImage x) : imageAlgebra →ₐ[F] R :=
  let eqv := Ideal.quotientKerAlgEquivOfSurjective present_surjective
  let L := Ideal.Quotient.liftₐ (RingHom.ker present) (V x) h
  L.comp eqv.symm.toAlgHom

lemma scheme_present {x : Table R} (h : OnImage x) (f : RingKey) :
    schemePoint h (present f) = V x f := by
  let eqv := Ideal.quotientKerAlgEquivOfSurjective present_surjective
  let L := Ideal.Quotient.liftₐ (RingHom.ker present) (V x) h
  change L (eqv.symm (eqv (Ideal.Quotient.mk _ f))) = _
  rw [eqv.symm_apply_apply]
  rfl

attribute [local instance] Sample.comm Sample.alg regularDomain

lemma scheme_entry {x : Table R} (h : OnImage x) (j : Key) :
    schemePoint h (entry j) = read x j :=
  (congrArg (schemePoint h) (MvPolynomial.aeval_X entry j).symm).trans
    ((scheme_present h (MvPolynomial.X j)).trans (MvPolynomial.aeval_X (read x) j))

lemma scheme_block {x : Table R} (h : OnImage x) (l : Label) :
    schemePoint h (generator l) = (factor l:R) * read x (key l) := by
  rw [generator_entry, map_mul, map_natCast, scheme_entry]

def overNormal {x : Table R} (h : OnImage x) : normalRing →ₐ[F] R :=
  (schemePoint h).comp realizeEquiv.symm.toAlgHom

lemma overRealize {x : Table R} (h : OnImage x) (a : imageAlgebra) :
    overNormal h (realizeHom a) = schemePoint h a :=
  congrArg (schemePoint h) (realizeEquiv.symm_apply_apply a)

theorem overZ {x : Table R} (h : OnImage x) :
    overNormal h normalZ = scalar x := by
  change overNormal h (realizeHom (generator (.inl ()))) = _
  rw [overRealize,scheme_block]
  simp [scalar,factor]

attribute [local instance] normalLocalization

def extension {x : Table R} (h : OnImage x) (hu : IsUnit (scalar x)) :
    regularRing →ₐ[F] R :=
  let p := overNormal h
  let u : IsUnit (p.toRingHom normalZ) := (overZ h).symm ▸ hu
  { IsLocalization.Away.lift normalZ u with
    commutes' := fun c => (IsLocalization.Away.lift_eq (S := regularRing) normalZ u
      (algebraMap F normalRing c)).trans (p.commutes c) }

lemma extend_normal {x : Table R} (h : OnImage x) (hu : IsUnit (scalar x))
    (a : normalRing) : extension h hu a.val = overNormal h a :=
  IsLocalization.Away.lift_eq (S := regularRing) (g := (overNormal h).toRingHom)
    normalZ (show IsUnit ((overNormal h).toRingHom normalZ) from (overZ h).symm ▸ hu) a

def generic : Point regularRing where
  z := Units.mkOfMulEqOne normalZ.val
    ⟨fun g => (g.1:F)⁻¹,Generated.coord GroupCoordinate.zi⟩
    (Subtype.ext (funext fun g => mul_inv_cancel₀ g.1.ne_zero))
  x i := ⟨fun g => g.2.1 i.1 i.2,Generated.coord (GroupCoordinate.a i)⟩
  y i := ⟨fun g => g.2.2 i.1 i.2,Generated.coord (GroupCoordinate.b i)⟩
  dx := Subtype.ext (funext fun g =>
    (Matrix.det_fin_two _).symm.trans g.2.1.det_coe)
  dy := Subtype.ext (funext fun g =>
    (Matrix.det_fin_two _).symm.trans g.2.2.det_coe)

def evaluatePoint (p : regularRing →ₐ[F] R) : Point R where
  z := Units.map p.toMonoidHom generic.z
  x i := p (generic.x i)
  y i := p (generic.y i)
  dx := by simpa only [map_sub,map_mul,map_one] using congrArg p generic.dx
  dy := by simpa only [map_sub,map_mul,map_one] using congrArg p generic.dy

lemma evaluate_block (p : regularRing →ₐ[F] R) (i : Label) :
    p (block generic i) = block (evaluatePoint p) i := by
  rcases i with _|i|j|ij|ijk
  all_goals simp [block,evaluatePoint]

lemma realize_generic (i : Label) : block generic i = (realizeHom (generator i)).val := by
  rcases i with _|i|j|ij|ijk
  all_goals rfl

theorem lift {x : Table R} (h : OnImage x) (hu : IsUnit (scalar x)) :
    omega (point (evaluatePoint (extension h hu))) = x := by
  have e (i : Label) :
      (factor i : R) * read (omega (point (evaluatePoint (extension h hu)))) (key i) =
        (factor i : R) * read x (key i) := by
    rw [← block_key, ← evaluate_block, realize_generic, extend_normal, overRealize, scheme_block]
  funext i
  apply Matrix.ext
  intro j k
  obtain ⟨l,hl⟩ := key_surj ⟨i,j,k⟩
  have hh := e l
  rw [hl] at hh
  have hf : IsUnit (factor l : R) := by
    simpa using (isUnit_iff_ne_zero.mpr (factor_ne l)).map (algebraMap F R)
  exact hf.mul_left_cancel hh

lemma scalar_omega {S : Type*} [CommRing S] (g : ProductGroup S) :
    scalar (omega g) = g.1.val := by
  have e := block_key (asPoint g) (.inl ())
  simpa [scalar,factor,block] using e.symm

lemma scalar_mul {S : Type*} [CommRing S] (x y : Table S) :
    scalar (x*y) = scalar x * scalar y := by
  let i : BasisIndex 0 := (0,0)
  change (x 0 * y 0) i i = x 0 i i * y 0 i i
  rw [Matrix.mul_apply]
  simp [Fintype.sum_prod_type, BasisIndex, Slot, shape, Axis, deg, i]

lemma scalar_one {S : Type*} [CommRing S] : scalar (1:Table S) = 1 := by
  simpa only [map_one] using scalar_omega (1:ProductGroup S)
def scalars (S : Type) [CommRing S] [Algebra F S] : model S →* S where
  toFun x := scalar x.val
  map_one' := scalar_one
  map_mul' x y := scalar_mul x.val y.val

def inclusion (S : Type) [CommRing S] [Algebra F S] : ProductGroup S →* model S where
  toFun g := ⟨omega g, omega_mem g⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g h := Subtype.ext (map_mul _ g h)

theorem unit_locus {S : Type} [CommRing S] [Algebra F S] (x : model S) :
    IsUnit x ↔ IsUnit (scalar x.val) := by
  refine ⟨fun h => h.map (scalars S),fun h => ?_⟩
  have he : inclusion S (point (evaluatePoint (extension x.property h))) = x :=
    Subtype.ext (lift x.property h)
  exact he ▸ IsUnit.map (inclusion S) (Group.isUnit _)

theorem omega_injective {S : Type*} [CommRing S] :
    Function.Injective (omega (R:=S)) := by
  intro g h e
  have hz : g.1 = h.1 := Units.ext ((scalar_omega _).symm.trans
    ((congrArg scalar e).trans (scalar_omega _)))
  have hb (i : Label) : block (asPoint g) i = block (asPoint h) i := by
    rw [block_key,block_key]
    change (factor i:S) * read (omega g) (key i) = (factor i:S) * read (omega h) (key i)
    rw [e]
  refine Prod.ext hz (Prod.ext ?_ ?_)
  all_goals ext i j
  · apply h.1.isUnit.mul_left_cancel
    simpa only [asPoint, block, Sum.elim_inr, Sum.elim_inl,hz] using hb (.inr (.inl (i,j)))
  apply (h.1.isUnit.pow 2).mul_left_cancel
  simpa only [asPoint,block,Sum.elim_inr,Sum.elim_inl,hz] using hb (.inr (.inr (.inl (i,j))))


theorem units_bijective (S : Type) [CommRing S] [Algebra F S] :
    Function.Bijective (inclusion S).toHomUnits := by
  constructor
  · intro g h he
    exact omega_injective (congrArg (fun x : (model S)ˣ => x.val.val) he)
  intro x
  have h := (unit_locus x.val).mp x.isUnit
  exact ⟨_,Units.ext (Subtype.ext (lift x.val.property h))⟩

def unitsEquivalence (S : Type) [CommRing S] [Algebra F S] :
    ProductGroup S ≃* (model S)ˣ :=
  MulEquiv.ofBijective _ (units_bijective S)

theorem underlying (S : Type) [CommRing S] [Algebra F S] (g : ProductGroup S) :
    (unitsEquivalence S g).val.val = omega g := rfl

def test : ClosedPoints → ℂ := algebraIndicator ∘ actualHomeo.symm

theorem test_restrict :
    test ∘ matrixPoint = algebraIndicator ∘ algebraMapPoint :=
  funext fun g => congrArg algebraIndicator
    ((congrArg actualHomeo.symm (matrix_eval g).symm).trans
      (actualHomeo.symm_apply_apply _))

/-- The obstruction on the polynomial closure of the five literal
highest weight matrices. No normality or compactness hypothesis.
The target test is specified by the Borel part of the spectral definition. -/
theorem matrix_counterexample :
    (∀ i, Realizes F (shape i)) ∧
    IsClosed {x : Table F | ZeroSet x} ∧
    IsDomain imageAlgebra ∧ Algebra.FiniteType F imageAlgebra ∧
    IsIntegrallyClosed imageAlgebra ∧ Function.Surjective present ∧
    (∀ x y : Table F, ZeroSet x → ZeroSet y → ZeroSet (x*y)) ∧
    IsOpenEmbedding matrixPoint ∧
    Set.range matrixPoint = {x : ClosedPoints | scalar x.val ≠ 0} ∧
    HasCompactSupport test ∧ (∀ p, ∀ᶠ q in 𝓝 p, test q = test p) ∧
    ∀ χ : Character, SmoothTwist χ →
      ¬ HY.BorelTests (twist χ (test ∘ matrixPoint)) := by
  obtain ⟨⟨hc,hl⟩,ht⟩ := HY.single_counterexample
  rw [test_restrict]
  exact ⟨realizes,closed_zero,image_domain,finite_type,image_closed,present_surjective,
    fun x y hx hy => (onImage_iff _).mp
      (closed_mul ((onImage_iff x).mpr hx) ((onImage_iff y).mpr hy)),
    matrix_embedding,matrix_range,hc.comp_homeomorph actualHomeo.symm, fun p =>
      (actualHomeo.symm.continuous.continuousAt (x := p)).eventually
        (hl (actualHomeo.symm p)),ht⟩

end BKN.Five.Highest
#print axioms BKN.Five.Highest.extend_sum
#print axioms BKN.Five.Highest.closed_mul
#print axioms BKN.Five.Highest.omega_mem
#print axioms BKN.Five.Highest.lift
#print axioms BKN.Five.Highest.omega_injective
#print axioms BKN.Five.Highest.unit_locus
#print axioms BKN.Five.Highest.units_bijective
#print axioms BKN.Five.Highest.underlying
#print axioms BKN.Five.Highest.matrix_counterexample
