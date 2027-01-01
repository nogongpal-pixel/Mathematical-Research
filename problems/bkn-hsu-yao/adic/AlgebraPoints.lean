/-
Model ID: GPT-6 (exact ID unavailable)
Rational points on the relative integral closure.  Relates the polynomial
model to Mathlib's integralClosure and the pointwise topology on AlgHom.
-/
import MinimalLevi
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

noncomputable section
namespace BKN.Five
open Filter Topology Polynomial

/-- The regular functions, as functions on group points. -/
def regularRing : Subalgebra F (G → F) where
  carrier := Generated GroupCoordinate
  algebraMap_mem' c := Generated.const c
  add_mem' := Generated.add
  mul_mem' := Generated.mul

/-- The algebra of projected coordinates on the group. -/
def projectedRing : Subalgebra F regularRing where
  carrier := {v | ∃ a, Generated BaseCoordinate a ∧ a ∘ project = v.val}
  algebraMap_mem' c := ⟨_, Generated.const c, rfl⟩
  add_mem' := by
    rintro _ _ ⟨u, hu, eu⟩ ⟨v, hv, ev⟩
    exact ⟨_, hu.add hv, congrArg₂ (· + ·) eu ev⟩
  mul_mem' := by
    rintro _ _ ⟨u, hu, eu⟩ ⟨v, hv, ev⟩
    exact ⟨_, hu.mul hv, congrArg₂ (· * ·) eu ev⟩

/-- The relative integral closure inside the group function algebra. -/
def normalRing : Subalgebra F regularRing :=
  (integralClosure projectedRing regularRing).restrictScalars F

private lemma integral_monic_sum {R B : Type} [CommRing R] [CommRing B] [Nontrivial B]
    [Algebra R B] (x : B) :
    IsIntegral R x ↔ ∃ (n : ℕ) (a : Fin (n+1) → R),
      x^(n+1) + ∑ i, algebraMap R B (a i) * x^i.val = 0 := by
  constructor
  · rintro ⟨p,hm,hp⟩
    change aeval x p = 0 at hp
    have hd : 0 < p.natDegree := hm.natDegree_pos.mpr (by
      rintro rfl
      rw [map_one] at hp
      exact one_ne_zero hp)
    rw [aeval_eq_sum_range, Finset.sum_range_succ_comm, hm.coeff_natDegree, one_smul,
      ← Fin.sum_univ_eq_sum_range] at hp
    simp only [Algebra.smul_def] at hp
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [hn] at hp
    exact ⟨n, fun i => p.coeff i.val, hp⟩
  · rintro ⟨n,a,h⟩
    refine ⟨_, monic_X_pow_add (degree_sum_fin_lt a), ?_⟩
    change aeval x (X^(n+1) + ∑ i, C (a i) * X^i.val) = 0
    simpa only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C] using h

def regularEval (g : G) : regularRing →ₐ[F] F :=
  (Pi.evalAlgHom F (fun _ : G => F) g).comp regularRing.val

theorem normalRing_iff (u : regularRing) :
    u ∈ normalRing ↔ IntegralOverBase u.val := by
  change IsIntegral projectedRing u ↔ _
  rw [integral_monic_sum]
  constructor
  · rintro ⟨n,a,h⟩
    choose b hb eb using fun i => show ∃ v, Generated BaseCoordinate v ∧
      v ∘ project = (a i).val.val from (a i).property
    refine ⟨n,b,hb,fun g => ?_⟩
    have h' := congrArg (regularEval g) h
    simp only [map_add, map_pow, map_sum, map_mul, map_zero] at h'
    have e (i) : regularEval g (algebraMap projectedRing regularRing (a i)) = b i (project g) :=
      congrFun (eb i).symm g
    simp only [e] at h'
    exact h'
  · rintro ⟨n,b,hb,h⟩
    let a (i) : projectedRing :=
      ⟨⟨b i ∘ project, (hb i).pull project base_regular⟩, b i, hb i, rfl⟩
    refine ⟨n,a,Subtype.ext ?_⟩
    funext g
    change regularEval g (u^(n+1) + ∑ i, algebraMap projectedRing regularRing (a i) * u^i.val) = regularEval g 0
    simp only [map_add, map_pow, map_sum, map_mul, map_zero]
    exact h g

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

abbrev AlgebraPoint := normalRing →ₐ[F] F

/-- Pointwise topology, induced from the product of all regular coordinates. -/
instance pointTopology : TopologicalSpace AlgebraPoint :=
  TopologicalSpace.induced (fun p : AlgebraPoint => (p : normalRing → F)) inferInstance

def algebraMapPoint (g : G) : AlgebraPoint :=
  (regularEval g).comp normalRing.val

private def indexOf (v : normalRing) : Entry :=
  ⟨v.val.val,v.val.property,(normalRing_iff v.val).mp v.property⟩

private def elementOf (i : Entry) : normalRing :=
  ⟨⟨i.val, i.property.1⟩,(normalRing_iff _).mpr i.property.2⟩

private def baseElement {u : Space → F} (h : BaseCoordinate u) : normalRing :=
  let a : projectedRing := ⟨⟨u ∘ project, base_regular _ h⟩,u,Generated.coord h,rfl⟩
  ⟨a.val,(integralClosure projectedRing regularRing).algebraMap_mem a⟩

/-- Equality of polynomial functions on the group propagates to the model. -/
private lemma relation (x : normalModel) {u v : Extended → F}
    (hu : Generated ExtraCoordinate u) (hv : Generated ExtraCoordinate v)
    (e : ∀ g, u (graphMap g) = v (graphMap g)) : u x.val = v x.val := by
  have hr := x.property _ (hu.add ((Generated.const (-1)).mul hv)) (by
    intro g
    rw [e, neg_one_mul, add_neg_cancel])
  rw [neg_one_mul, ← sub_eq_add_neg] at hr
  exact sub_eq_zero.mp hr

private lemma gen_index (v : normalRing) :
    Generated ExtraCoordinate (fun x => x.2 (indexOf v)) :=
  .coord (ExtraCoordinate.extra _)

def modelToPoint (x : normalModel) : AlgebraPoint where
  toFun u := x.val.2 (indexOf u)
  map_zero' := relation x (gen_index 0) (.const 0) (fun _ => rfl)
  map_one' := relation x (gen_index 1) (.const 1) (fun _ => rfl)
  map_mul' u v := relation x (gen_index (u*v)) ((gen_index u).mul (gen_index v)) (fun _ => rfl)
  map_add' u v := relation x (gen_index (u+v)) ((gen_index u).add (gen_index v)) (fun _ => rfl)
  commutes' c := relation x (gen_index (algebraMap F _ c)) (.const c) (fun _ => rfl)

private def asCoords (p : AlgebraPoint) : Extended :=
  ((p (baseElement .z),fun i => p (baseElement (.a i)),
    fun j => p (baseElement (.b j)),fun i j => p (baseElement (.ab i j)),
    fun i j k => p (baseElement (.aab i j k))),fun i => p (elementOf i))

private lemma coords_base (p : AlgebraPoint) {u : Space → F} (h : BaseCoordinate u) :
    p (baseElement h) = u (asCoords p).1 := by cases h <;> rfl

private lemma evaluation (p : AlgebraPoint) {u : Extended → F}
    (h : Generated ExtraCoordinate u) :
    ∃ v : normalRing, (∀ g, v.val.val g = u (graphMap g)) ∧ p v = u (asCoords p) := by
  induction h with
  | coord hu =>
    cases hu with
    | base h => exact ⟨baseElement h,fun _ => rfl,coords_base p h⟩
    | extra i => exact ⟨elementOf i,fun _ => rfl,rfl⟩
  | const c => exact ⟨algebraMap F _ c,fun _ => rfl,p.commutes c⟩
  | add _ _ a b =>
    obtain ⟨v,hv,ev⟩ := a
    obtain ⟨w,hw,ew⟩ := b
    exact ⟨v+w,fun g => congrArg₂ (· + ·) (hv g) (hw g),by rw [map_add,ev,ew]⟩
  | mul _ _ a b =>
    obtain ⟨v,hv,ev⟩ := a
    obtain ⟨w,hw,ew⟩ := b
    exact ⟨v*w,fun g => congrArg₂ (· * ·) (hv g) (hw g),by rw [map_mul,ev,ew]⟩

def pointToModel (p : AlgebraPoint) : normalModel := by
  refine ⟨asCoords p, fun _ hu he => ?_⟩
  obtain ⟨v,hv,ev⟩ := evaluation p hu
  have ez : v = 0 := Subtype.ext (Subtype.ext (funext fun g => (hv g).trans (he g)))
  rw [←ev,ez,map_zero]

private lemma recover_base (x : normalModel) {u : Space → F} (h : BaseCoordinate u) :
    (modelToPoint x) (baseElement h) = u x.val.1 :=
  relation x (gen_index (baseElement h)) (.coord (ExtraCoordinate.base h)) (fun _ => rfl)

theorem model_point_inverse (x : normalModel) : pointToModel (modelToPoint x) = x := by
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  refine Prod.ext (recover_base x .z) ?_
  refine Prod.ext (funext fun i => recover_base x (.a i)) ?_
  refine Prod.ext (funext fun j => recover_base x (.b j)) ?_
  exact Prod.ext (funext fun i => funext fun j => recover_base x (.ab i j))
    (funext fun i => funext fun j => funext fun k => recover_base x (.aab i j k))

theorem point_model_inverse (p : AlgebraPoint) : modelToPoint (pointToModel p) = p :=
  AlgHom.ext fun _ => rfl

private lemma continuous_eval (u : normalRing) : Continuous (fun p : AlgebraPoint => p u) :=
  (continuous_apply u).comp (show Continuous (fun p : AlgebraPoint => (p : normalRing → F)) from
    continuous_induced_dom)

def modelHomeo : normalModel ≃ₜ AlgebraPoint where
  toFun := modelToPoint
  invFun := pointToModel
  left_inv := model_point_inverse
  right_inv := point_model_inverse
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    exact continuous_pi fun v => (continuous_apply (indexOf v)).comp continuous_subtype_val.snd
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (Continuous.prodMk (continuous_eval (baseElement .z))
      ((continuous_pi fun i => continuous_eval (baseElement (.a i))).prodMk
        ((continuous_pi fun j => continuous_eval (baseElement (.b j))).prodMk
          ((continuous_pi fun i => continuous_pi fun j =>
            continuous_eval (baseElement (.ab i j))).prodMk
             (continuous_pi fun i => continuous_pi fun j => continuous_pi fun k =>
              continuous_eval (baseElement (.aab i j k))))))).prodMk
      (continuous_pi fun i => continuous_eval (elementOf i))

theorem modelHomeo_eval (g : G) :
    modelHomeo (normalMap g) = algebraMapPoint g :=
  AlgHom.ext fun _ => rfl

def algebraIndicator : AlgebraPoint → ℂ := normalIndicator ∘ modelHomeo.symm

theorem algebra_restriction : algebraIndicator ∘ algebraMapPoint = normalIndicator ∘ normalMap := by
  funext g
  exact congrArg normalIndicator ((congrArg modelHomeo.symm (modelHomeo_eval g).symm).trans
    (modelHomeo.symm_apply_apply _))

/-- The same compact test on rational algebra points obstructs every twist. -/
theorem algebraObstruction :
    HasCompactSupport algebraIndicator ∧
      (∀ p, ∀ᶠ q in 𝓝 p, algebraIndicator q = algebraIndicator p) ∧
      ∀ χ : Character, SmoothTwist χ →
        ¬ MinimalLevi (twist χ (algebraIndicator ∘ algebraMapPoint)) := by
  obtain ⟨⟨hc,hl⟩,ht⟩ := minimalLeviObstruction
  rw [algebra_restriction]
  exact ⟨hc.comp_homeomorph modelHomeo.symm, fun p =>
    (modelHomeo.symm.continuous.continuousAt (x := p)).eventually (hl _),ht⟩

theorem noAlgebraInclusion :
    ¬ ∃ χ : Character, SmoothTwist χ ∧
      ∀ f : AlgebraPoint → ℂ, HasCompactSupport f → (∀ p, ∀ᶠ q in 𝓝 p, f q = f p) →
        MinimalLevi (twist χ (f ∘ algebraMapPoint)) := by
  rintro ⟨χ,hs,h⟩
  obtain ⟨hc,hl,ht⟩ := algebraObstruction
  exact ht χ hs (h algebraIndicator hc hl)

/-- The first coordinate of the projected point. -/
def projectedZ : projectedRing :=
  ⟨⟨fun g => (g.1 : F), Generated.coord GroupCoordinate.z⟩,_,Generated.coord BaseCoordinate.z,rfl⟩

def normalZ : normalRing :=
  ⟨projectedZ.val,(integralClosure projectedRing regularRing).algebraMap_mem projectedZ⟩

private def invZ : regularRing :=
  ⟨fun g => (g.1 : F)⁻¹, Generated.coord GroupCoordinate.zi⟩

private theorem z_mul_inv : projectedZ.val * invZ = 1 :=
  Subtype.ext (funext fun g => mul_inv_cancel₀ g.1.ne_zero)

private lemma clear_z {f : G → F} (h : Generated GroupCoordinate f) :
    ∃ (n : ℕ) (u : Space → F), Generated BaseCoordinate u ∧
      ∀ g : G, f g * (g.1:F)^n = u (project g) := by
  have z : Generated BaseCoordinate (fun p => p.1) := .coord BaseCoordinate.z
  induction h with
  | coord hc =>
    cases hc with
    | z => exact ⟨0,_,z,fun _ => by rw [pow_zero, mul_one]; rfl⟩
    | zi => exact ⟨1,_,.const 1,fun g => by rw [pow_one, inv_mul_cancel₀ g.1.ne_zero]⟩
    | a i => exact ⟨1,_,.coord (BaseCoordinate.a i),fun g => by rw [pow_one, mul_comm]; rfl⟩
    | b i => exact ⟨2,_,.coord (BaseCoordinate.b i),fun g => mul_comm _ _⟩
  | const c => exact ⟨0,_,.const c,fun _ => by rw [pow_zero, mul_one]⟩
  | add _ _ a b =>
    obtain ⟨n,u,hu,eu⟩ := a
    obtain ⟨m,v,hv,ev⟩ := b
    refine ⟨n+m,_,(hu.mul (z.pow m)).add (hv.mul (z.pow n)),fun g => ?_⟩
    rw [←eu,←ev,pow_add,add_mul]
    dsimp only [project]
    rw [mul_assoc,mul_assoc, mul_comm ((g.1:F)^m)]
  | mul _ _ a b =>
    obtain ⟨n,u,hu,eu⟩ := a
    obtain ⟨m,v,hv,ev⟩ := b
    exact ⟨n+m,_,hu.mul hv,fun g => by rw [←eu,←ev,pow_add,mul_mul_mul_comm]⟩

/-- Localizing the projected coordinate ring at z recovers the algebra of regular functions on the group. -/
theorem projectedLocalization : IsLocalization.Away projectedZ regularRing := by
  refine IsLocalization.Away.mk _ (isUnit_iff_exists_inv.mpr ⟨invZ,z_mul_inv⟩) ?_ ?_
  · intro v
    obtain ⟨n,u,hu,e⟩ := clear_z v.property
    exact ⟨n,⟨⟨_, hu.pull project base_regular⟩,u,hu,rfl⟩,Subtype.ext (funext e)⟩
  · intro a b e
    exact ⟨0,by rw [show a = b from Subtype.ext e]⟩

/-- The same localization after taking the integral closure in regular functions. -/
theorem normalLocalization : IsLocalization.Away normalZ regularRing := by
  haveI := projectedLocalization
  refine IsLocalization.Away.mk _ (isUnit_iff_exists_inv.mpr ⟨invZ,z_mul_inv⟩) ?_ ?_
  · intro v
    obtain ⟨n,a,e⟩ := IsLocalization.Away.surj projectedZ v
    exact ⟨n,⟨a.val,(integralClosure projectedRing regularRing).algebraMap_mem a⟩,e⟩
  · intro a b e
    exact ⟨0,by rw [show a = b from Subtype.ext e]⟩

def groupLocus : Set AlgebraPoint := {p | p normalZ ≠ 0}

attribute [local instance] normalLocalization

private def extendedPoint (p : groupLocus) : regularRing →ₐ[F] F :=
  let h : IsUnit (p.val.toRingHom normalZ) := isUnit_iff_ne_zero.mpr p.property
  { IsLocalization.Away.lift normalZ h with
    commutes' := fun c => (IsLocalization.Away.lift_eq (S := regularRing) normalZ h
      (algebraMap F normalRing c)).trans (p.val.commutes c) }

private theorem extension_eq (p : groupLocus) (u : normalRing) :
    extendedPoint p u.val = p.val u :=
  IsLocalization.Away.lift_eq (S := regularRing) (g := p.val.toRingHom) normalZ
    (isUnit_iff_ne_zero.mpr p.property) u

private theorem extended_cont (v : regularRing) :
    Continuous (fun p : groupLocus => extendedPoint p v) := by
  obtain ⟨n,a,e⟩ := IsLocalization.Away.surj normalZ v
  have eq : (fun p : groupLocus => extendedPoint p v) =
      (fun p : groupLocus => p.val a / (p.val normalZ)^n) := by
    funext p
    apply (eq_div_iff (pow_ne_zero n (show p.val normalZ ≠ 0 from p.property))).mpr
    have h := congrArg (extendedPoint p) e
    rw [map_mul, map_pow] at h
    rw [←extension_eq, ←extension_eq]
    exact h
  rw [eq]
  exact ((continuous_eval a).comp continuous_subtype_val).div
    (((continuous_eval normalZ).comp continuous_subtype_val).pow n)
    (fun p => pow_ne_zero n (show p.val normalZ ≠ 0 from p.property))

private def matrixAt (T : G → SL)
    (h : ∀ i j, Generated GroupCoordinate (fun g => T g i j))
    (p : groupLocus) : SL := by
  let e (i j : Fin 2) : regularRing := ⟨fun g => T g i j,h i j⟩
  have idet : e 0 0 * e 1 1 - e 0 1 * e 1 0 = 1 := by
    apply Subtype.ext
    funext g
    have d := Matrix.SpecialLinearGroup.det_coe (T g)
    rw [Matrix.det_fin_two] at d
    exact d
  refine ⟨Matrix.of fun i j => extendedPoint p (e i j), ?_⟩
  rw [Matrix.det_fin_two]
  have hd := congrArg (extendedPoint p) idet
  rw [map_sub,map_mul,map_mul,map_one] at hd
  exact hd

private def pointGroup (p : groupLocus) : G :=
  (Units.mk0 (p.val normalZ) p.property,
    matrixAt (fun g => g.2.1) (fun i j => .coord (GroupCoordinate.a (i,j))) p,
    matrixAt (fun g => g.2.2) (fun i j => .coord (GroupCoordinate.b (i,j))) p)

private lemma extended_value (p : groupLocus) {f : G → F} (h : Generated GroupCoordinate f) :
    extendedPoint p ⟨f,h⟩ = f (pointGroup p) := by
  induction h with
  | coord hc =>
    cases hc with
    | z => exact extension_eq p normalZ
    | zi =>
      have h := congrArg (extendedPoint p) z_mul_inv
      rw [map_mul, map_one] at h
      change extendedPoint p invZ = (p.val normalZ)⁻¹
      exact (inv_eq_of_mul_eq_one_right (by
        rw [←extension_eq p normalZ]
        exact h)).symm
    | a i => rfl
    | b i => rfl
  | const c => exact (extendedPoint p).commutes c
  | @add f g hf hg ih jh =>
    change extendedPoint p ((⟨f,hf⟩ : regularRing) + (⟨g,hg⟩ : regularRing)) = _
    rw [map_add,ih,jh]
  | @mul f g hf hg ih jh =>
    change extendedPoint p ((⟨f,hf⟩ : regularRing) * (⟨g,hg⟩ : regularRing)) = _
    rw [map_mul,ih,jh]

private def groupPoint (g : G) : groupLocus := ⟨algebraMapPoint g, g.1.ne_zero⟩

private lemma extended_group (g : G) (v : regularRing) :
    extendedPoint (groupPoint g) v = v.val g := by
  obtain ⟨n,a,e⟩ := IsLocalization.Away.surj normalZ v
  have h := congrArg (extendedPoint (groupPoint g)) e
  rw [map_mul,map_pow] at h
  have h' := congrArg (regularEval g) e
  rw [map_mul,map_pow] at h'
  apply mul_right_cancel₀ (pow_ne_zero n g.1.ne_zero)
  change extendedPoint (groupPoint g) v * (groupPoint g).val normalZ ^ n =
    regularEval g v * regularEval g ((algebraMap normalRing regularRing) normalZ) ^ n
  rw [←extension_eq, h']
  exact h.trans (extension_eq (groupPoint g) a)

private theorem group_coord_cont (u : G → F) (hu : GroupCoordinate u) : Continuous u := by
  cases hu with
  | z => exact Units.continuous_val.comp continuous_fst
  | zi => exact (Units.continuous_val.comp continuous_fst).inv₀ (fun g => g.1.ne_zero)
  | a i => exact (continuous_subtype_val.comp continuous_snd.fst).matrix_elem _ _
  | b i => exact (continuous_subtype_val.comp continuous_snd.snd).matrix_elem _ _

theorem continuous_algebraMapPoint : Continuous algebraMapPoint := by
  apply continuous_induced_rng.mpr
  exact continuous_pi fun v => Generated.cont v.val.property group_coord_cont

/-- The principal open z ≠ 0 is precisely the group in its usual topology. -/
def groupHomeo : G ≃ₜ groupLocus where
  toFun := groupPoint
  invFun := pointGroup
  left_inv g := Prod.ext (Units.ext rfl) (Prod.ext
    (Matrix.SpecialLinearGroup.ext _ _ fun i j => extended_group g
      ⟨_,Generated.coord (GroupCoordinate.a (i,j))⟩)
    (Matrix.SpecialLinearGroup.ext _ _ fun i j => extended_group g
      ⟨_,Generated.coord (GroupCoordinate.b (i,j))⟩))
  right_inv p := Subtype.ext <| AlgHom.ext fun v =>
    (extended_value p v.val.property).symm.trans (extension_eq p v)
  continuous_toFun := continuous_algebraMapPoint.subtype_mk _
  continuous_invFun := by
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
    · exact Units.isEmbedding_val₀.continuous_iff.mpr
        ((continuous_eval normalZ).comp continuous_subtype_val)
    · exact (continuous_matrix fun i j => extended_cont
        ⟨_,Generated.coord (GroupCoordinate.a (i,j))⟩).subtype_mk _
    · exact (continuous_matrix fun i j => extended_cont
        ⟨_,Generated.coord (GroupCoordinate.b (i,j))⟩).subtype_mk _

theorem groupHomeo_eq (g : G) : (groupHomeo g).val = algebraMapPoint g := rfl

theorem openEmbedding_group : IsOpenEmbedding algebraMapPoint :=
  (show IsOpen groupLocus from isOpen_ne_fun (continuous_eval normalZ) continuous_const)
    |>.isOpenEmbedding_subtypeVal.comp groupHomeo.isOpenEmbedding

theorem range_group : Set.range algebraMapPoint = groupLocus := by
  ext p
  constructor
  · rintro ⟨g,rfl⟩
    exact g.1.ne_zero
  · intro h
    exact ⟨groupHomeo.symm ⟨p,h⟩,congrArg Subtype.val (groupHomeo.apply_symm_apply ⟨p,h⟩)⟩

end BKN.Five
#print axioms BKN.Five.normalRing_iff
#print axioms BKN.Five.modelHomeo_eval
#print axioms BKN.Five.algebraObstruction
#print axioms BKN.Five.noAlgebraInclusion
#print axioms BKN.Five.projectedLocalization
#print axioms BKN.Five.normalLocalization
#print axioms BKN.Five.openEmbedding_group
#print axioms BKN.Five.range_group
