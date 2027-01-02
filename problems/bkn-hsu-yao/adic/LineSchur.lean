/-
Model ID: GPT-6 (exact ID unavailable)
Every nonzero smooth admissible irreducible isometric action of
Q₅× is given by a smooth unitary character. The argument starts
in arbitrary dimension and works with algebraic linear maps.
-/
import LineFamilies
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

noncomputable section
open Filter Topology Module
namespace BKN.Five.Line

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

abbrev Action (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  Fˣ →* Module.End ℂ E

def vectors (π : Action E) (K : Subgroup Fˣ) : Submodule ℂ E where
  carrier := {v | ∀ g ∈ K, π g v = v}
  zero_mem' := fun _ _ => map_zero _
  add_mem' hv hw g hg := (map_add _ _ _).trans (congrArg₂ (· + ·) (hv g hg) (hw g hg))
  smul_mem' c _ hv g hg := (map_smul _ _ _).trans (congrArg (c • ·) (hv g hg))

structure Admissible (π : Action E) : Prop where
  smooth : ∀ v : E, ∃ K : Subgroup Fˣ, IsOpen (K : Set Fˣ) ∧ v ∈ vectors π K
  finite : ∀ K : Subgroup Fˣ, IsOpen (K : Set Fˣ) → FiniteDimensional ℂ (vectors π K)
  simple : ∀ U : Submodule ℂ E, (∀ g, ∀ v ∈ U, π g v ∈ U) → U = ⊥ ∨ U = ⊤
  unitary : ∀ g v, ‖π g v‖ = ‖v‖

variable {π : Action E}


lemma comm (π : Action E) (g h : Fˣ) (v : E) : π g (π h v) = π h (π g v) :=
  by rw [← Module.End.mul_apply,← map_mul,mul_comm g h,map_mul,Module.End.mul_apply]

variable [Nontrivial E]

theorem Admissible.finite_dim (h : Admissible π) : FiniteDimensional ℂ E := by
  obtain ⟨v,hv⟩ := exists_ne (0:E)
  obtain ⟨K,hK,hvK⟩ := h.smooth v
  have hs : ∀ g, ∀ u ∈ vectors π K, π g u ∈ vectors π K := fun g u hu a ha => (comm π a g u).trans (congrArg (π g) (hu a ha))
  have he := (h.simple _ hs).resolve_left ((vectors π K).ne_bot_iff.mpr ⟨v,hvK,hv⟩)
  have k := h.finite K hK
  rw [he] at k
  exact Module.Finite.equiv Submodule.topEquiv

lemma Admissible.scalar (h : Admissible π) (g : Fˣ) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ v : E, π g v = a • v := by
  letI : FiniteDimensional ℂ E := h.finite_dim
  obtain ⟨a,ha⟩ := (π g).exists_eigenvalue
  have s : ∀ u, ∀ v ∈ (π g).eigenspace a, π u v ∈ (π g).eigenspace a := by
    intro u v hv
    rw [End.mem_eigenspace_iff,comm π g u,End.mem_eigenspace_iff.mp hv,map_smul]
  have et := (h.simple _ s).resolve_left (End.hasEigenvalue_iff.mp ha)
  have e (v : E) := End.mem_eigenspace_iff.mp (Submodule.eq_top_iff'.mp et v)
  refine ⟨a,?_,e⟩
  obtain ⟨v,hv⟩ := exists_ne (0:E)
  apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hv)
  rw [← norm_smul,← e v,h.unitary,one_mul]

def ActsBy (π : Action E) (η : UnitDatum) := ∀ g v, π g v = (η g:ℂ) • v

theorem Admissible.character (h : Admissible π) : ∃ η, Tempered η ∧ ActsBy π η := by
  choose a ha e using h.scalar
  obtain ⟨v,hv⟩ := exists_ne (0:E)
  have na (g : Fˣ) : a g ≠ 0 := norm_ne_zero_iff.mp (fun h0 => one_ne_zero ((ha g).symm.trans h0))
  have h1 : a 1 = 1 := by
    apply smul_left_injective ℂ hv
    change a 1 • v = 1 • v
    rw [← e,map_one,one_smul]
    rfl
  have hm (g u : Fˣ) : a (g*u) = a g * a u := by
    apply smul_left_injective ℂ hv
    change a (g*u) • v = (a g * a u) • v
    rw [← e,map_mul,End.mul_apply,e u,e g,mul_smul]
  let η : UnitDatum := ⟨⟨fun g => Units.mk0 (a g) (na g), Units.ext h1⟩, fun g u => Units.ext (hm g u)⟩
  refine ⟨η,⟨ha,?_⟩,e⟩
  obtain ⟨K,ho,hk⟩ := h.smooth v
  filter_upwards [ho.mem_nhds K.one_mem] with g hg
  exact Units.ext (smul_left_injective ℂ hv ((e g v).symm.trans ((hk g hg).trans (one_smul ℂ _).symm)))

lemma ActsBy.unique {η ω : UnitDatum} (hη : ActsBy π η) (hω : ActsBy π ω) : η = ω :=
  let ⟨v,hv⟩ := exists_ne (0:E)
  MonoidHom.ext fun g => Units.ext (smul_left_injective ℂ hv ((hη g v).symm.trans (hω g v)))

theorem Admissible.one (h : Admissible π) : finrank ℂ E = 1 := by
  obtain ⟨v,hv⟩ := exists_ne (0:E)
  obtain ⟨η,_,e⟩ := h.character
  have s : ∀ g, ∀ u ∈ Submodule.span ℂ {v}, π g u ∈ Submodule.span ℂ {v} := fun g u hu => (e g u).symm ▸ Submodule.smul_mem _ _ hu
  have t := (h.simple _ s).resolve_left (mt Submodule.span_singleton_eq_bot.mp hv)
  rw [← finrank_top ℂ E, ← t,finrank_span_singleton hv]

def scalarAction (η : UnitDatum) : Action ℂ where
  toFun g := (η g:ℂ) • (1:Module.End ℂ ℂ)
  map_one' := by simp
  map_mul' g h := by simp only [map_mul,Units.val_mul,mul_smul,smul_mul_assoc,one_mul]

lemma scalar_by (η : UnitDatum) : ActsBy (scalarAction η) η := fun _ _ => rfl

theorem scalar_admissible {η : UnitDatum} (h : Tempered η) :
    Admissible (scalarAction η) := by
  have ker : (η.ker : Set Fˣ) = (fun z => (η z:ℂ)) ⁻¹' {1} :=
    Set.ext fun _ => ⟨fun hu => congrArg Units.val (MonoidHom.mem_ker.mp hu), fun hu => Units.ext hu⟩
  have ho : IsOpen (η.ker : Set Fˣ) := ker.symm ▸ IsLocallyConstant.iff_isOpen_fiber.mp (theta_lc h.2) 1
  refine ⟨fun v => ⟨η.ker,ho,?_⟩,fun _ _ => inferInstance,fun U _ => eq_bot_or_eq_top U,?_⟩
  · intro g hg
    rw [scalar_by η g v,MonoidHom.mem_ker.mp hg,Units.val_one,one_smul]
  intro g v
  rw [scalar_by η g v,norm_smul,h.1,one_mul]

/-- The unramified twist of a coefficient, with its test function. -/
def zeta (f : Fˣ → ℂ) (π : Action E) (v : E) (ℓ : Module.Dual ℂ E) (x : ℂˣ) (z : Fˣ) :=
  f z * ℓ ((x:ℂ) ^ level z • π z v)

omit [Nontrivial E] in
lemma zeta_eq {η : UnitDatum} (h : ActsBy π η) (f : Fˣ → ℂ)
    (v : E) (ℓ : Module.Dual ℂ E) (x : ℂˣ) :
    zeta f π v ℓ x = fun z => ℓ v * integrand f η x z := by
  funext z
  rw [zeta,integrand,h,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

end BKN.Five.Line
#print axioms BKN.Five.Line.Admissible.finite_dim
#print axioms BKN.Five.Line.Admissible.character
#print axioms BKN.Five.Line.ActsBy.unique
#print axioms BKN.Five.Line.Admissible.one
#print axioms BKN.Five.Line.scalar_admissible
#print axioms BKN.Five.Line.zeta_eq
