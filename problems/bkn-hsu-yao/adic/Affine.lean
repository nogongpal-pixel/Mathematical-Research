/-
Model ID: GPT-6 (exact ID unavailable)
Realization of the affine image algebra over all test algebras and
of its rational points with their finite coordinate topology.
-/
import Curves
noncomputable section
namespace BKN.Five.Standard
open Filter Topology
attribute [local instance] Sample.comm Sample.alg regularDomain
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

/-- Coordinate labels in the five blocks. Off-diagonal symmetry
allows repetitions in the last block. -/
abbrev Label := Unit ⊕ Idx ⊕ Idx ⊕ (Idx × Idx) ⊕ (Idx × Idx × Idx)

def block {R : Type*} [CommRing R] (p : Point R) : Label → R :=
  Sum.elim (fun _ => ↑p.z)
    (Sum.elim (fun i => (p.z:R) * p.x i)
      (Sum.elim (fun j => (p.z:R)^2 * p.y j)
        (Sum.elim (fun ij => (p.z:R)^2 * p.x ij.1 * p.y ij.2)
          (fun ijk =>
            let i := ijk.1
            let j := ijk.2.1
            (p.z:R)^2 * (p.x i * p.x j + p.x (i.1,j.2) * p.x (j.1,i.2)) * p.y ijk.2.2))))

def imageAlgebra : Subalgebra F All :=
  Algebra.adjoin F (Set.range (block universal))

lemma image_le : imageAlgebra ≤ algebra := by
  refine Algebra.adjoin_le ?_
  have z : (universal.z:All) ∈ algebra := by
    simpa only [zpow_one] using scalar 1 universal
  have x (i : Idx) : universal.x i ∈ algebra := x_mem universal i
  have y (i : Idx) : universal.y i ∈ algebra := y_mem universal i
  have zz := algebra.pow_mem z 2
  rintro _ ⟨(_|i|j|⟨i,j⟩|⟨i,j,k⟩), rfl⟩
  · exact z
  · exact algebra.mul_mem z (x i)
  · exact algebra.mul_mem zz (y j)
  · exact algebra.mul_mem (algebra.mul_mem zz (x i)) (y j)
  · exact algebra.mul_mem (algebra.mul_mem zz
      (algebra.add_mem (algebra.mul_mem (x i) (x j))
        (algebra.mul_mem (x (i.1,j.2)) (x (j.1,i.2))))) (y k)


theorem finite_type : Algebra.FiniteType F imageAlgebra :=
  (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_def.mpr
    ⟨_,Set.finite_range (block universal),rfl⟩)

lemma block_restrict (i : Label) (g : G) :
    restrict (block universal i) g = block (ofG g) i := by
  rcases i with _|i|j|ij|ijk <;> rfl

lemma generated (u : All) (hu : u ∈ imageAlgebra) :
    Generated HY.Blocks (restrict u) := by
  induction hu using Algebra.adjoin_induction
  · rcases ‹_ ∈ Set.range (block universal)› with ⟨(_|i|j|⟨i,j⟩|⟨i,j,k⟩),rfl⟩
    · exact .coord HY.Blocks.z
    · exact .coord (.a i)
    · exact .coord (.b j)
    · exact .coord (.ab i j)
    · exact .coord (.sym i j k)
  · exact .const _
  · exact Generated.add (by assumption) (by assumption)
  · exact Generated.mul (by assumption) (by assumption)

lemma block_regular {w : G → F} (h : HY.Blocks w) : Generated GroupCoordinate w := by
  have z : Generated GroupCoordinate (fun g => (g.1:F)) := .coord .z
  have x (i : Idx) : Generated GroupCoordinate (fun g => g.2.1 i.1 i.2) := .coord (.a i)
  have y (i : Idx) : Generated GroupCoordinate (fun g => g.2.2 i.1 i.2) := .coord (.b i)
  cases h with
  | z => exact z
  | a i => exact z.mul (x i)
  | b j => exact (z.pow 2).mul (y j)
  | ab i j => exact ((z.pow 2).mul (x i)).mul (y j)
  | sym i j k =>
    exact ((z.pow 2).mul (((x i).mul (x j)).add
      ((x (i.1,j.2)).mul (x (j.1,i.2))))).mul (y k)

lemma block_normal_eq : HY.blockRing = normalRing := HY.block_eq.trans normal_eq.symm

def realize (u : imageAlgebra) : normalRing :=
  let h := generated _ u.property
  let b : regularRing := ⟨restrict u.val, h.pull id (fun _ hw => block_regular hw)⟩
  ⟨b, block_normal_eq ▸ (show b ∈ HY.blockRing from h)⟩

def realizeHom : imageAlgebra →ₐ[F] normalRing where
  toFun := realize
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

lemma realize_inj : Function.Injective realizeHom := fun u v h =>
  Subtype.ext (funext (rational_dense (image_le u.property) (image_le v.property)
    (congrFun (congrArg (fun w : normalRing => w.val.val) h))))

def generator (i : Label) : imageAlgebra :=
  ⟨block universal i,Algebra.subset_adjoin (Set.mem_range_self _)⟩

lemma realize_lift {u : G → F} (h : Generated HY.Blocks u) :
    ∃ v : imageAlgebra, (realizeHom v).val.val = u := by
  induction h with
  | coord q =>
    cases q with
    | z => exact ⟨generator (.inl ()),rfl⟩
    | a i => exact ⟨generator (.inr (.inl i)),rfl⟩
    | b j => exact ⟨generator (.inr (.inr (.inl j))),rfl⟩
    | ab i j => exact ⟨generator (.inr (.inr (.inr (.inl (i,j))))),rfl⟩
    | sym i j k => exact ⟨generator (.inr (.inr (.inr (.inr (i,j,k))))),rfl⟩
  | const c => exact ⟨algebraMap F _ c,rfl⟩
  | add _ _ e f => exact e.elim fun a ha => f.elim fun b hb =>
      ⟨a+b,congrArg₂ (· + ·) ha hb⟩
  | mul _ _ e f => exact e.elim fun a ha => f.elim fun b hb =>
      ⟨a*b,congrArg₂ (· * ·) ha hb⟩

lemma realize_surj : Function.Surjective realizeHom := fun u =>
  (realize_lift (show u.val ∈ HY.blockRing from
    block_normal_eq.symm ▸ u.property)).elim fun a ha => ⟨a,Subtype.ext (Subtype.ext ha)⟩

def realizeEquiv : imageAlgebra ≃ₐ[F] normalRing :=
  AlgEquiv.ofBijective realizeHom ⟨realize_inj,realize_surj⟩

theorem image_closed : IsIntegrallyClosed imageAlgebra := by
  haveI : IsIntegrallyClosed ↥normalRing :=
    (congrArg (fun A : Subalgebra F regularRing => IsIntegrallyClosed ↥A)
      block_normal_eq).mp block_closed
  exact IsIntegrallyClosed.of_equiv (R := ↥normalRing) (S := ↥imageAlgebra) realizeEquiv.symm.toRingEquiv


theorem image_domain : IsDomain imageAlgebra :=
  Function.Injective.isDomain realizeHom realize_inj

abbrev X := imageAlgebra →ₐ[F] F

def coords (p : X) : Label → F := fun i => p (generator i)

/-- Use the ordinary finite coordinate topology to define rational points. -/
instance coordTopology : TopologicalSpace X :=
  TopologicalSpace.induced coords inferInstance

def embed (g : G) : X := (algebraMapPoint g).comp realizeHom

theorem coordinates (g : G) : coords (embed g) = block (ofG g) :=
  funext fun i => block_restrict i g

lemma coordinate_continuous (i : Label) : Continuous (fun p : X => p (generator i)) :=
  (continuous_apply i).comp (show Continuous coords from continuous_induced_dom)


abbrev Polys := MvPolynomial Label F

def presentation : Polys →ₐ[F] imageAlgebra := MvPolynomial.aeval generator

lemma presentation_surj : Function.Surjective presentation := by
  intro v
  have hv : v.val ∈ Algebra.adjoin F (Set.range (block universal)) := v.property
  rw [Algebra.adjoin_range_eq_range_aeval] at hv
  obtain ⟨p,hp⟩ := hv
  refine ⟨p,Subtype.ext ?_⟩
  change (imageAlgebra.val.comp (MvPolynomial.aeval generator)) p = v.val
  rw [MvPolynomial.comp_aeval]
  exact hp

lemma evaluate {R : Type*} [CommRing R] [Algebra F R]
    (p : imageAlgebra →ₐ[F] R) (f : Polys) :
    p (presentation f) = MvPolynomial.aeval (fun i => p (generator i)) f :=
  DFunLike.congr_fun (MvPolynomial.comp_aeval generator p) f

lemma sample_coord (s : Sample) (i : Label) :
    eval s (block universal i) = block s.p i := by
  rcases i with _|i|j|ij|ijk <;> rfl

/-- Test the defining ideal on all F-algebras, including nonreduced ones. -/
theorem ker_sample (f : Polys) : presentation f = 0 ↔
    ∀ s : Sample, MvPolynomial.aeval (block s.p) f = 0 := by
  have e (s : Sample) : (presentation f).val s =
      MvPolynomial.aeval (block s.p) f :=
    (evaluate ((eval s).comp imageAlgebra.val) f).trans
      (congrArg (fun a : Label → s.R => MvPolynomial.aeval a f)
        (funext (sample_coord s)))
  exact ⟨fun h s => (e s).symm.trans (congrArg (fun v : imageAlgebra => v.val s) h),
    fun h => Subtype.ext (funext fun s => (e s).trans (h s))⟩

theorem ker_rational (f : Polys) : presentation f = 0 ↔
    ∀ g : G, MvPolynomial.aeval (block (ofG g)) f = 0 :=
  ⟨fun h g => (ker_sample f).mp h (sample g), fun h =>
    Subtype.ext (dense_zero (image_le (presentation f).property)
      (funext fun g => (evaluate (embed g) f).trans
        ((congrArg (fun x : Label → F => MvPolynomial.aeval x f) (coordinates g)).trans (h g))))⟩

theorem poly_continuous (f : Polys) :
    Continuous (fun x : Label → F => MvPolynomial.aeval x f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.aeval_C] using
      (continuous_const : Continuous fun _ : Label → F => algebraMap F F a)
  | add _ _ e h => simpa only [map_add] using e.add h
  | mul_X _ i e => simpa only [map_mul,MvPolynomial.aeval_X] using e.mul (continuous_apply i)

lemma evaluation_continuous (u : imageAlgebra) : Continuous (fun p : X => p u) := by
  obtain ⟨f,rfl⟩ := presentation_surj u
  simp only [evaluate]
  exact (poly_continuous f).comp (show Continuous coords from continuous_induced_dom)

def locus : Set (Label → F) :=
  {x | ∀ f : Polys, (∀ g : G, MvPolynomial.aeval (block (ofG g)) f = 0) →
    MvPolynomial.aeval x f = 0}

lemma closed_locus : IsClosed locus := by
  simp only [locus,Set.setOf_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun _ =>
    isClosed_eq (poly_continuous f) continuous_const

def descent (x : locus) : X :=
  let eqv := Ideal.quotientKerAlgEquivOfSurjective presentation_surj
  let L := Ideal.Quotient.liftₐ (RingHom.ker presentation) (MvPolynomial.aeval x.val)
    (fun f h => x.property f ((ker_rational f).mp h))
  L.comp eqv.symm.toAlgHom

lemma descent_apply (x : locus) (f : Polys) :
    descent x (presentation f) = MvPolynomial.aeval x.val f := by
  let eqv := Ideal.quotientKerAlgEquivOfSurjective presentation_surj
  let L := Ideal.Quotient.liftₐ (RingHom.ker presentation) (MvPolynomial.aeval x.val)
    (fun f h => x.property f ((ker_rational f).mp h))
  change L (eqv.symm (eqv (Ideal.Quotient.mk _ f))) = _
  rw [eqv.symm_apply_apply]
  rfl

lemma descent_coords (x : locus) : coords (descent x) = x.val := funext fun i =>
  (congrArg (descent x) (MvPolynomial.aeval_X generator i).symm).trans
    ((descent_apply x (MvPolynomial.X i)).trans (MvPolynomial.aeval_X x.val i))

def toLocus (p : X) : locus :=
  ⟨coords p,fun f h => (evaluate p f).symm.trans
    ((congrArg p ((ker_rational f).mpr h)).trans (map_zero p))⟩

lemma descent_inverse (p : X) : descent (toLocus p) = p := by
  ext u
  obtain ⟨f,rfl⟩ := presentation_surj u
  exact (descent_apply _ _).trans (evaluate p f).symm

def affineHomeo : X ≃ₜ locus where
  toFun := toLocus
  invFun := descent
  left_inv := descent_inverse
  right_inv x := Subtype.ext (descent_coords x)
  continuous_toFun := Continuous.subtype_mk (show Continuous coords from continuous_induced_dom) _
  continuous_invFun := continuous_induced_rng.mpr
    (show Continuous (coords ∘ descent) from
      (show coords ∘ descent = Subtype.val from funext descent_coords).symm ▸ continuous_subtype_val)

lemma algebra_eval_continuous (u : normalRing) : Continuous (fun p : AlgebraPoint => p u) :=
  (continuous_apply u).comp (show Continuous (fun p : AlgebraPoint => (p : normalRing → F))
    from continuous_induced_dom)

def ofAlgebra (p : AlgebraPoint) : X := p.comp realizeHom

def toAlgebra (p : X) : AlgebraPoint := p.comp realizeEquiv.symm.toAlgHom

def comparison : AlgebraPoint ≃ₜ X where
  toFun := ofAlgebra
  invFun := toAlgebra
  left_inv p := AlgHom.ext (fun u => congrArg p (realizeEquiv.apply_symm_apply u))
  right_inv p := AlgHom.ext (fun u => congrArg p (realizeEquiv.symm_apply_apply u))
  continuous_toFun := continuous_induced_rng.mpr
    (continuous_pi fun i => algebra_eval_continuous (realizeHom (generator i)))
  continuous_invFun := continuous_induced_rng.mpr
    (continuous_pi fun u => evaluation_continuous (realizeEquiv.symm u))

def finiteCoordinates : AlgebraPoint ≃ₜ locus := comparison.trans affineHomeo

def groupPoint (g : G) : locus :=
  ⟨block (ofG g),fun _ h => h g⟩

lemma finite_eval (g : G) :
    finiteCoordinates (algebraMapPoint g) = groupPoint g :=
  Subtype.ext (coordinates g)

lemma group_embedding : IsOpenEmbedding groupPoint :=
  (show finiteCoordinates ∘ algebraMapPoint = groupPoint from funext finite_eval) ▸
    finiteCoordinates.isOpenEmbedding.comp openEmbedding_group

def indicator : locus → ℂ := algebraIndicator ∘ finiteCoordinates.symm

lemma restrict_indicator :
    indicator ∘ groupPoint = algebraIndicator ∘ algebraMapPoint :=
  funext fun g => congrArg algebraIndicator
    ((congrArg finiteCoordinates.symm (finite_eval g).symm).trans
      (finiteCoordinates.symm_apply_apply _))

theorem group_range : Set.range groupPoint =
    {x : locus | x.val (.inl ()) ≠ 0} := by
  ext x
  obtain ⟨p,rfl⟩ := finiteCoordinates.surjective x
  rw [← show finiteCoordinates ∘ algebraMapPoint = groupPoint from funext finite_eval,
    Set.range_comp, range_group]
  exact ⟨fun ⟨q,hq,h⟩ => (finiteCoordinates.injective h) ▸ hq, fun h => ⟨p,h,rfl⟩⟩

/-- The test is fixed on the literal polynomial zero locus of the
finite block map, before quantifying over the smooth twists. -/
theorem affine_counterexample :
    IsClosed locus ∧ IsDomain imageAlgebra ∧ Algebra.FiniteType F imageAlgebra ∧
    IsIntegrallyClosed imageAlgebra ∧ IsOpenEmbedding groupPoint ∧
    Set.range groupPoint = {x : locus | x.val (.inl ()) ≠ 0} ∧
    HasCompactSupport indicator ∧
    (∀ p, ∀ᶠ q in 𝓝 p, indicator q = indicator p) ∧
    ∀ χ : Character, SmoothTwist χ →
      ¬ HY.BorelTests (twist χ (indicator ∘ groupPoint)) := by
  obtain ⟨⟨hc,hl⟩,ht⟩ := HY.single_counterexample
  rw [restrict_indicator]
  exact ⟨closed_locus,image_domain,finite_type,image_closed,group_embedding,group_range,
    hc.comp_homeomorph finiteCoordinates.symm, fun p =>
      (finiteCoordinates.symm.continuous.continuousAt (x := p)).eventually
        (hl (finiteCoordinates.symm p)),ht⟩

end BKN.Five.Standard
#print axioms BKN.Five.Standard.ker_sample
#print axioms BKN.Five.Standard.ker_rational
#print axioms BKN.Five.Standard.finiteCoordinates
#print axioms BKN.Five.Standard.affine_counterexample
