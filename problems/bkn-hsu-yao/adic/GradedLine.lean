/-
Model ID: GPT-6 (exact ID unavailable)
Putting together the graded L-representation, the toric algebra points,
the proof of locality and the exact line criterion for the central twist.
-/
import LineReciprocity
import LineRepresentations
import AffineLine

noncomputable section
namespace BKN.Five.Local.Graded
open Line
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {E : Type} [AddCommGroup E] [Module ℂ E]

abbrev LRep (E : Type) [AddCommGroup E] [Module ℂ E] :=
  ℂˣ × W →* Module.End ℂ E

def Grading (ρ : LRep E) : Prop := ∀ z : ℂˣ, ρ (z,1) = (z:ℂ) • 1

def weights (ρ : LRep E) : Set ℤ :=
  {n | ∃ v : E, v ≠ 0 ∧ ∀ z : ℂˣ, ρ (z,1) v = (z:ℂ)^n • v}

def weil (ρ : LRep E) : W →* Module.End ℂ E :=
  ρ.comp (MonoidHom.inr ℂˣ W)

def Simple (ρ : LRep E) : Prop :=
  ∀ U : Submodule ℂ E, (∀ g, ∀ v ∈ U, ρ g v ∈ U) → U = ⊥ ∨ U = ⊤

variable {ρ : LRep E}

lemma action (h : Grading ρ) (z : ℂˣ) (w : W) :
    ρ (z,w) = (z:ℂ) • weil ρ w := by
  have e : (z,w) = (z,(1:W)) * ((1:ℂˣ),w) := by simp
  rw [e,map_mul,h,smul_mul_assoc,one_mul]
  rfl

lemma parameter (h : Grading ρ) (η : UnitDatum) :
    Artin.twist (weil ρ) (Artin.parameter η) =
    ρ.comp ((Artin.parameter η).prod (MonoidHom.id W)) :=
  MonoidHom.ext fun w => (action h _ w).symm

lemma simple (h : Grading ρ) (hs : Simple ρ) : Artin.Simple (weil ρ) :=
  fun U hu => hs U fun ⟨z,w⟩ v hv => (congrArg (fun a : Module.End ℂ E => a v)
    (action h z w)).symm ▸ U.smul_mem (z:ℂ) (hu w v hv)

theorem weight_one [Nontrivial E] (h : Grading ρ) : weights ρ = {1} := by
  ext n
  constructor
  · rintro ⟨v,hv,hg⟩
    let z := Units.mk0 (2:ℂ) (by norm_num)
    have e : (z:ℂ)^n = (z:ℂ) := smul_left_injective ℂ hv ((hg z).symm.trans (congrArg (fun b : Module.End ℂ E => b v) (h z)))
    have a := congrArg norm e
    rw [norm_zpow,show ‖(z:ℂ)‖ = 2 from Complex.norm_ofNat 2] at a
    exact (zpow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).injective (a.trans (zpow_one _).symm)
  rintro (rfl : n = 1)
  obtain ⟨v,hv⟩ := exists_ne (0:E)
  exact ⟨v,hv,fun z => by rw [zpow_one,h]; rfl⟩

variable [FiniteDimensional ℂ E]

/-- The test space uses all matrix coefficients and the determinant
on twisted inertia invariants. -/
def space (ρ : LRep E) : Set (Fˣ → ℂ) :=
  {f | MatrixSpace (Artin.family (weil ρ) Artin.parameter) f}

lemma equality (ρ : LRep E) : space ρ = Artin.space (weil ρ) :=
  matrix_set _

theorem classification (h : Grading ρ) (hs : Simple ρ)
    (hd : Module.finrank ℂ E ≠ 1) (f : Fˣ → ℂ) :
    f ∈ space ρ ↔ IsLocallyConstant f ∧ HasCompactSupport f :=
  matrix_iff.trans
    (Artin.simple_classification _ (simple h hs) hd Artin.parameter f)

variable [Nontrivial E]

theorem locality (h : Grading ρ) : Toric.Local (weights ρ) (space ρ) :=
  (Toric.local_iff (weight_one h) _).mpr
    (fun _ hf _ hg => matrix_locality (Artin.coherent _ Artin.compatibility)
      (Artin.nonzero _ _) hf hg)

theorem criterion (h : Grading ρ) (θ : UnitDatum) :
    Toric.Inclusion (weights ρ) (space ρ) θ ↔
    smooth θ ∧ ∃ v : E, v ≠ 0 ∧ ∀ w, ρ (1,w) v = (θ (Artin.coordinate w):ℂ) • v :=
  (Toric.inclusion_iff (weight_one h) _ θ).trans
    ((congrArg (fun A => TwistInclusion A θ) (equality ρ)).to_iff.trans
      (Artin.line_test _ θ))

theorem no_twist (h : Grading ρ) (hs : Simple ρ) (hd : Module.finrank ℂ E ≠ 1) :
    ¬∃ θ, Toric.Inclusion (weights ρ) (space ρ) θ := by
  rw [equality ρ]
  exact fun ⟨θ,hθ⟩ => Artin.simple_no_twist _ (simple h hs) hd Artin.parameter ⟨θ, (Toric.inclusion_iff (weight_one h) _ θ).mp hθ⟩

/-- A single regular-coordinate test excluding every group character. -/
theorem single_failure (h : Grading ρ) (hs : Simple ρ) (hd : Module.finrank ℂ E ≠ 1) :
    ∃ g : Toric.Point (weights ρ) → ℂ, IsLocallyConstant g ∧ HasCompactSupport g ∧
      ∀ θ : UnitDatum, Line.act θ (g ∘ Toric.embed (weights ρ)) ∉ space ρ := by
  let e := Toric.model (weight_one h)
  refine ⟨disc ∘ e.symm,disc_lc.comp_continuous e.symm.continuous,disc_cc.comp_homeomorph e.symm,fun θ hθ => ?_⟩
  have he : (disc ∘ e.symm) ∘ Toric.embed (weights ρ) = Line.restriction disc := Toric.comp_model _ _
  rw [he] at hθ
  have hz := vanish_at_origin disc_lc (((classification h hs hd _).mp hθ).2)
  have d : disc 0 = 1 := Set.indicator_of_mem (by simp [ball]) (1 : F → ℂ)
  exact one_ne_zero (d.symm.trans hz)

end BKN.Five.Local.Graded

namespace BKN.Five.Local.Standard
open Graded

local instance nontrivial : Nontrivial V :=
  Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [dimension]; decide)

lemma higher : Module.finrank ℂ V ≠ 1 := by rw [dimension]; decide

lemma restriction_eq : Graded.weil ρ = weil := MonoidHom.ext restriction

theorem cubic :
    Grading ρ ∧ Simple ρ ∧ Module.finrank ℂ V = 2 ∧
    IsLocallyConstant (fun w => Graded.weil ρ w) ∧ (Set.range (Graded.weil ρ)).Finite ∧
    Graded.weights ρ = {1} ∧ IsDomain (Toric.ring (Graded.weights ρ)) ∧
    IsIntegrallyClosed (Toric.ring (Graded.weights ρ)) ∧
    (∀ f, f ∈ Graded.space ρ ↔ IsLocallyConstant f ∧ HasCompactSupport f) ∧
    Toric.Local (Graded.weights ρ) (Graded.space ρ) ∧
    (¬ ∃ θ, Toric.Inclusion (Graded.weights ρ) (Graded.space ρ) θ) ∧
    (∃ g : Toric.Point (Graded.weights ρ) → ℂ, IsLocallyConstant g ∧ HasCompactSupport g ∧
      ∀ θ : UnitDatum, Line.act θ (g ∘ Toric.embed (Graded.weights ρ)) ∉ Graded.space ρ) :=
  have hw := weight_one (ρ := ρ) grading
  ⟨grading,irreducible,dimension,restriction_eq.symm ▸ smooth,
    restriction_eq.symm ▸ finite_image,hw,Toric.domain hw,Toric.normal hw,
    Graded.classification grading irreducible higher,Graded.locality grading,
    Graded.no_twist grading irreducible higher,Graded.single_failure grading irreducible higher⟩

/-- The existence assertion cannot hold even on the subclass with
locality, irreducibility and locally constant finite Weil image. -/
theorem negative :
    ¬(∀ (E : Type) [AddCommGroup E] [Module ℂ E] [Nontrivial E] [FiniteDimensional ℂ E],
      ∀ r : LRep E, Grading r → Simple r →
      IsLocallyConstant (fun w => Graded.weil r w) → (Set.range (Graded.weil r)).Finite →
      Toric.Local (Graded.weights r) (Graded.space r) →
      ∃ θ, Toric.Inclusion (Graded.weights r) (Graded.space r) θ) :=
  fun h => Graded.no_twist (ρ := ρ) grading irreducible higher
    (h V ρ grading irreducible (restriction_eq.symm ▸ smooth)
       (restriction_eq.symm ▸ finite_image) (Graded.locality grading))

end BKN.Five.Local.Standard

#print axioms BKN.Five.Local.Graded.parameter
#print axioms BKN.Five.Local.Graded.weight_one
#print axioms BKN.Five.Local.Graded.classification
#print axioms BKN.Five.Local.Graded.locality
#print axioms BKN.Five.Local.Graded.criterion
#print axioms BKN.Five.Local.Graded.no_twist
#print axioms BKN.Five.Local.Graded.single_failure
#print axioms BKN.Five.Local.Standard.cubic
#print axioms BKN.Five.Local.Standard.negative
