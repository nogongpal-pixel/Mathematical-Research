/-
Model ID: GPT-6 (exact ID unavailable)
The toric monoid over Q₅ from its integral dual semigroup.
All algebra points with their topology of pointwise convergence.
-/
import LineFamilies

noncomputable section
namespace BKN.Five.Toric
open Polynomial
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000

def dual (S : Set ℤ) : Set ℤ := {n | ∀ m ∈ S, 0 ≤ m*n}
def coordinate (z : Fˣ) : F := z
def monomial (n : ℤ) (z : Fˣ) : F := (z:F)^n
def ring (S : Set ℤ) : Subalgebra F (Fˣ → F) :=
  Algebra.adjoin F (monomial '' dual S)

abbrev Point (S : Set ℤ) := ring S →ₐ[F] F

instance topology (S : Set ℤ) : TopologicalSpace (Point S) :=
  TopologicalSpace.induced (fun x : Point S => (x : ring S → F)) inferInstance

def embed (S : Set ℤ) (z : Fˣ) : Point S :=
  (Pi.evalAlgHom F (fun _ => F) z).comp (ring S).val

variable {S : Set ℤ}

lemma dual_one (h : S = {1}) : dual S = Set.Ici 0 := by
  ext n
  simp [dual,h]

lemma monomial_one : monomial 1 = coordinate := funext fun _ => zpow_one _

lemma adjoin (h : S = {1}) : ring S = Algebra.adjoin F {coordinate} := by
  rw [ring,dual_one h]
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro g ⟨n,hn,rfl⟩
    have e : monomial n = coordinate ^ n.toNat := by
      funext z
      rw [monomial,Pi.pow_apply,coordinate,← zpow_natCast,Int.toNat_of_nonneg hn]
    rw [e]
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton coordinate)) _
  exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr ⟨1,show (0:ℤ) ≤ 1 by decide,monomial_one⟩)

def Xcoord (h : S = {1}) : ring S :=
  ⟨coordinate,(adjoin h).symm ▸ Algebra.subset_adjoin (Set.mem_singleton coordinate)⟩

lemma eval_at (h : S = {1}) (P : F[X]) (z : Fˣ) :
    embed S z (aeval (Xcoord h) P) = P.eval (z:F) := by
  rw [← aeval_algHom_apply]
  rfl

lemma bijective (h : S = {1}) : Function.Bijective (aeval (R := F) (Xcoord h)) := by
  constructor
  · intro P Q e
    have inj : Function.Injective (fun n : ℤ => (↑(uniformizer ^ n) : F)) := fun _ _ he => (Line.level_prime _).symm.trans ((congrArg Line.level (Units.val_injective he)).trans (Line.level_prime _))
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective inj).mono ?_
    rintro _ ⟨n,rfl⟩
    exact (eval_at h P _).symm.trans ((congrArg (embed S (uniformizer^n)) e).trans (eval_at h Q _))
  rintro ⟨y,hy⟩
  rw [adjoin h, Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨P,hP⟩ := hy
  exact ⟨P,Subtype.ext ((aeval_subalgebra_coe P (ring S) (Xcoord h)).trans hP)⟩

def polynomialEquiv (h : S = {1}) : F[X] ≃ₐ[F] ring S :=
  AlgEquiv.ofBijective (aeval (Xcoord h)) (bijective h)

def affine (h : S = {1}) (x : F) : Point S :=
  (aeval x).comp (polynomialEquiv h).symm.toAlgHom

lemma at_poly (h : S = {1}) (x : F) (P : F[X]) :
    affine h x (aeval (Xcoord h) P) = P.eval x := by
  change aeval x ((polynomialEquiv h).symm (polynomialEquiv h P)) = _
  rw [AlgEquiv.symm_apply_apply]
  rfl

theorem left_inverse (h : S = {1}) (x : F) : affine h x (Xcoord h) = x := by
  have e := at_poly h x X
  rwa [aeval_X,eval_X] at e

theorem right_inverse (h : S = {1}) (p : Point S) : affine h (p (Xcoord h)) = p := by
  apply AlgHom.ext
  intro y
  obtain ⟨P,rfl⟩ := (bijective h).2 y
  rw [at_poly,← aeval_algHom_apply]
  rfl

def model (h : S = {1}) : F ≃ₜ Point S where
  toFun := affine h
  invFun p := p (Xcoord h)
  left_inv := left_inverse h
  right_inv := right_inverse h
  continuous_toFun := continuous_induced_rng.mpr
    (continuous_pi fun y => ((polynomialEquiv h).symm y).continuous)
  continuous_invFun := (continuous_apply _).comp
    (show Continuous (fun p : Point S => (p : ring S → F)) from continuous_induced_dom)

lemma model_embed (h : S = {1}) (z : Fˣ) : model h (z:F) = embed S z :=
  right_inverse h (embed S z)

theorem normal (h : S = {1}) : IsIntegrallyClosed (ring S) :=
  IsIntegrallyClosed.of_equiv (polynomialEquiv h).toRingEquiv

theorem domain (h : S = {1}) : IsDomain (ring S) :=
  (polynomialEquiv h).symm.injective.isDomain _

def monoid (h : S = {1}) : CommMonoid (Point S) := (model h).symm.toEquiv.commMonoid

theorem embedding_mul (h : S = {1}) (z w : Fˣ) :
    letI := monoid h
    embed S (z*w) = embed S z * embed S w := by
  letI := monoid h
  change embed S (z*w) = model h ((model h).symm (embed S z) * (model h).symm (embed S w))
  exact (model_embed h (z*w)).symm

theorem units (h : S = {1}) (p : Point S) :
    letI := monoid h
    IsUnit p ↔ p ∈ Set.range (embed S) := by
  letI := monoid h
  constructor
  · rintro ⟨u,rfl⟩
    have e := congrArg (model h).symm u.val_inv
    change (model h).symm (model h ((model h).symm u.val * (model h).symm u.inv)) = (model h).symm (model h 1) at e
    rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply] at e
    have he : (model h).symm u.val ≠ 0 := fun h0 => zero_ne_one ((zero_mul _).symm.trans ((congrArg (· * _) h0.symm).trans e))
    refine ⟨Units.mk0 _ he,?_⟩
    rw [← model_embed h,Units.val_mk0,Homeomorph.apply_symm_apply]
  rintro ⟨z,rfl⟩
  have he : embed S 1 = 1 := (model_embed h 1).symm
  exact ⟨⟨embed S z,embed S z⁻¹,by rw [← embedding_mul h,mul_inv_cancel,he],by rw [← embedding_mul h, inv_mul_cancel,he]⟩,rfl⟩

def Local (S : Set ℤ) (A : Set (Fˣ → ℂ)) :=
  ∀ f ∈ A, ∀ g : Point S → ℂ, IsLocallyConstant g → (g ∘ embed S)*f ∈ A

def Inclusion (S : Set ℤ) (A : Set (Fˣ → ℂ)) (θ : UnitDatum) :=
  ∀ g : Point S → ℂ, IsLocallyConstant g → HasCompactSupport g → Line.act θ (g ∘ embed S) ∈ A

lemma comp_embed (h : S = {1}) (g : Point S → ℂ) :
    g ∘ embed S = Line.restriction (g ∘ model h) :=
  funext fun z => congrArg g (model_embed h z).symm

lemma comp_model (h : S = {1}) (f : F → ℂ) :
    (f ∘ (model h).symm) ∘ embed S = Line.restriction f := by
  funext z
  rw [Function.comp_apply,Function.comp_apply,← model_embed h,Homeomorph.symm_apply_apply,Line.restriction]

theorem inclusion_iff (h : S = {1}) (A : Set (Fˣ → ℂ)) (θ : UnitDatum) :
    Inclusion S A θ ↔ Line.TwistInclusion A θ := by
  constructor
  · intro e f hf hc
    have a := e (f ∘ (model h).symm) (hf.comp_continuous (model h).symm.continuous) (hc.comp_homeomorph _)
    rwa [comp_model] at a
  intro e g hg hc
  rw [comp_embed h]
  exact e _ (hg.comp_continuous (model h).continuous) (hc.comp_homeomorph _)

theorem local_iff (h : S = {1}) (A : Set (Fˣ → ℂ)) :
    Local S A ↔ ∀ f ∈ A, ∀ g, IsLocallyConstant g → Line.restriction g * f ∈ A := by
  constructor
  · intro e f hf g hg
    have a := e f hf _ (hg.comp_continuous (model h).symm.continuous)
    rwa [comp_model] at a
  intro e f hf g hg
  rw [comp_embed h]
  exact e f hf _ (hg.comp_continuous (model h).continuous)

theorem product_character (h : S = {1}) (p q : Point S) {n : ℤ} (hn : n ∈ dual S)
    (m : ring S) (hm : m.val = monomial n) :
    letI := monoid h
    (p*q) m = p m * q m := by
  letI := monoid h
  rw [dual_one h] at hn
  have em : m = Xcoord h ^ n.toNat := by
    apply Subtype.ext
    change m.val = coordinate ^ n.toNat
    rw [hm]
    funext z
    rw [monomial,Pi.pow_apply,coordinate,← zpow_natCast,Int.toNat_of_nonneg hn]
  have mul : (p*q) (Xcoord h) = p (Xcoord h) * q (Xcoord h) := left_inverse h _
  rw [em,map_pow,map_pow,map_pow,mul,mul_pow]

theorem injective (h : S = {1}) : Function.Injective (embed S) :=
  fun _ _ e => Units.ext (congrArg (fun p : Point S => p (Xcoord h)) e)

theorem continuous_embed (h : S = {1}) : Continuous (embed S) :=
  have e : embed S = model h ∘ Units.val := funext fun z => (model_embed h z).symm
  e.symm ▸ (model h).continuous.comp Units.continuous_val

end BKN.Five.Toric
#print axioms BKN.Five.Toric.dual_one
#print axioms BKN.Five.Toric.bijective
#print axioms BKN.Five.Toric.model_embed
#print axioms BKN.Five.Toric.normal
#print axioms BKN.Five.Toric.domain
#print axioms BKN.Five.Toric.embedding_mul
#print axioms BKN.Five.Toric.units
#print axioms BKN.Five.Toric.inclusion_iff
#print axioms BKN.Five.Toric.local_iff
#print axioms BKN.Five.Toric.product_character
#print axioms BKN.Five.Toric.injective
#print axioms BKN.Five.Toric.continuous_embed
