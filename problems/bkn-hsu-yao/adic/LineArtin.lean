/-
Model ID: GPT-6 (exact ID unavailable)
Arbitrary finite-dimensional representations of the Weil group of Q₅.
A root of an inverse determinant produces a stable line. Consequently
no irreducible of dimension greater than one contributes a factor.
-/
import FullCubic
import Mathlib.LinearAlgebra.Determinant

noncomputable section
open Module
namespace BKN.Five.Local.Artin
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000

abbrev Char := W →* ℂˣ

variable {E : Type} [AddCommGroup E] [Module ℂ E]
variable (R : W →* Module.End ℂ E) (χ : Char)

def twist : W →* Module.End ℂ E where
  toFun w := (χ w:ℂ) • R w
  map_one' := by simp
  map_mul' u v := by
    simp only [map_mul, Units.val_mul,mul_smul,smul_mul_assoc,mul_smul_comm]
    exact smul_comm _ _ _

def fixed : Submodule ℂ E where
  carrier := {v | ∀ w ∈ I, twist R χ w v = v}
  zero_mem' := fun _ _ => map_zero _
  add_mem' hx hy w hw :=
    (map_add _ _ _).trans (congrArg₂ (· + ·) (hx w hw) (hy w hw))
  smul_mem' c _ hx w hw :=
    (map_smul _ _ _).trans (congrArg (c • ·) (hx w hw))


lemma stable (w : W) (v : E) (hv : v ∈ fixed R χ) :
    twist R χ w v ∈ fixed R χ := by
  intro u hu
  have hc := Subgroup.Normal.conj_mem' (inferInstance : I.Normal) u hu w
  have h : twist R χ (w⁻¹ * u * w) v = v := hv _ hc
  have e := congrArg (twist R χ w) h
  rw [← Module.End.mul_apply,← map_mul,← mul_assoc, mul_inv_cancel_left, map_mul, Module.End.mul_apply] at e
  exact e

def operator : Module.End ℂ (fixed R χ) :=
  (twist R χ geometric).restrict (stable R χ geometric)

section
variable [FiniteDimensional ℂ E]

def D : Polynomial ℂ :=
  let b := finBasis ℂ (fixed R χ)
  (LinearMap.toMatrix b b (operator R χ)).charpolyRev

theorem unit_value : (D R χ).eval 0 = 1 := Matrix.eval_charpolyRev

open Polynomial in
lemma reverse_eval {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (x : ℂ) :
    M.charpolyRev.eval x = (1 - x • M).det := by
  rw [Matrix.charpolyRev, ← coe_evalRingHom,RingHom.map_det]
  have he : (1 - (X : Polynomial ℂ) • M.map C).map (eval x) = 1 - x • M := by
    ext i j
    rcases eq_or_ne i j with h|h
    · simp [h]
      exact mul_comm _ _
    simp [h]
    exact mul_comm _ _
  exact congrArg Matrix.det he

theorem det (x : ℂ) : (D R χ).eval x =
    LinearMap.det (1 - x • operator R χ : Module.End ℂ (fixed R χ)) := by
  rw [D,reverse_eval,← LinearMap.det_toMatrix (finBasis ℂ (fixed R χ)),map_sub,LinearMap.toMatrix_one,map_smul]

theorem root_iff (x : ℂ) : (D R χ).eval x = 0 ↔
    ∃ v : E, v ≠ 0 ∧ v ∈ fixed R χ ∧ v = x • twist R χ geometric v := by
  rw [det,LinearMap.det_eq_zero_iff_ker_ne_bot,Submodule.ne_bot_iff]
  constructor
  · rintro ⟨v,h,hv⟩
    refine ⟨v.val,fun e => hv (Subtype.ext e),v.property,?_⟩
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero] at h
    exact congrArg Subtype.val h
  rintro ⟨v,hv,hi,h⟩
  refine ⟨⟨v,hi⟩,?_, fun e => hv (congrArg Subtype.val e)⟩
  rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
  exact Subtype.ext h

end

theorem generate (H : Subgroup W) (hi : I ≤ H) (hf : geometric ∈ H) :
    ∀ w : W, w ∈ H := by
  have hir : inertia ≤ H.map W.subtype :=
    fun w hw => ⟨⟨w,Subgroup.mem_sup_left hw⟩, hi hw, rfl⟩
  have fr : Fr ∈ H.map W.subtype := ⟨frobenius,H.inv_mem_iff.mp hf,rfl⟩
  have h : W ≤ H.map W.subtype := sup_le hir (Subgroup.zpowers_le_of_mem fr)
  intro w
  obtain ⟨z,hz,e⟩ := h w.property
  exact (Subtype.ext e : z = w) ▸ hz

lemma cancel_action (g : W) (v : E) : R g⁻¹ (R g v) = v := by
  rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one]
  rfl

def lines (v : E) : Subgroup W where
  carrier := {g | ∃ c : ℂ, R g v = c • v}
  one_mem' := ⟨1,by simp⟩
  mul_mem' := fun {g h} ⟨a,ha⟩ ⟨b,hb⟩ =>
    ⟨b*a,by rw [map_mul,Module.End.mul_apply,hb,map_smul,ha,mul_smul]⟩
  inv_mem' := by
    rintro g ⟨a,ha⟩
    by_cases h : a = 0
    · have v0 : v = 0 := by
        rw [← cancel_action R g v,ha,h,zero_smul,map_zero]
      exact ⟨0,by simp [v0]⟩
    have e := cancel_action R g v
    rw [ha,map_smul] at e
    exact ⟨a⁻¹,(inv_smul_smul₀ h (R g⁻¹ v)).symm.trans (congrArg (a⁻¹ • ·) e)⟩

lemma twisted_line (v : E) {w : W} {c : ℂ} (h : v = c • twist R χ w v) :
    w ∈ lines R v := by
  apply (lines R v).inv_mem_iff.mp
  refine ⟨c * (χ w:ℂ),?_⟩
  have e := congrArg (R w⁻¹) h
  change R w⁻¹ v = R w⁻¹ (c • ((χ w:ℂ) • R w v)) at e
  rw [map_smul,map_smul,cancel_action,← mul_smul] at e
  exact e

def Simple : Prop := ∀ U : Submodule ℂ E, (∀ w : W, ∀ v ∈ U, R w v ∈ U) → U = ⊥ ∨ U = ⊤

variable [FiniteDimensional ℂ E]

theorem root_simple (hs : Simple R) {x : ℂ} (hx : (D R χ).eval x = 0) :
    finrank ℂ E = 1 := by
  obtain ⟨v,hv,hi,h⟩ := (root_iff R χ x).mp hx
  have hi0 : I ≤ lines R v := fun w hw => twisted_line R χ v (c := 1) ((hi w hw).symm.trans (one_smul _ _).symm)
  have all := generate _ hi0 (twisted_line R χ v h)
  have st : ∀ w, ∀ u ∈ Submodule.span ℂ {v}, R w u ∈ Submodule.span ℂ {v} := by
    intro w u hu
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨c,e⟩ := all w
    exact Submodule.mem_span_singleton.mpr ⟨a*c,by rw [map_smul,e,mul_smul]⟩
  have he := (hs _ st).resolve_left (mt Submodule.span_singleton_eq_bot.mp hv)
  rw [← finrank_top ℂ E,← he,finrank_span_singleton hv]

open Polynomial in
theorem simple_unit (hs : Simple R) (hd : finrank ℂ E ≠ 1) : D R χ = 1 := by
  have h0 : (D R χ).degree = 0 := by
    by_contra hn
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (D R χ) hn
    exact hd (root_simple R χ hs hx)
  have e := eq_C_of_degree_eq_zero h0
  have h := unit_value R χ
  rw [e,eval_C] at h
  rw [e,h,map_one]

def family (τ : UnitDatum → Char) : Line.Inverses := fun η => D R (τ η)

theorem simple_classification (hs : Simple R) (hd : finrank ℂ E ≠ 1)
    (τ : UnitDatum → Char) (f : Fˣ → ℂ) :
    Line.FullSpace (family R τ) f ↔ IsLocallyConstant f ∧ HasCompactSupport f :=
  have h : Line.Coherent (family R τ) :=
    fun _ _ _ => by simp only [family,simple_unit R _ hs hd,Polynomial.eval_one]
  (Line.full_iff h).trans (Line.unit_iff_compact fun _ => simple_unit R _ hs hd)

theorem simple_no_twist (hs : Simple R) (hd : finrank ℂ E ≠ 1) (τ : UnitDatum → Char) :
    ¬∃ θ, Line.TwistInclusion {f | Line.FullSpace (family R τ) f} θ :=
  Line.no_twist (D := family R τ) (fun _ => simple_unit R _ hs hd)
    (fun _ hf => ⟨hf.1,hf.2.2.1.reg⟩)

end BKN.Five.Local.Artin
#print axioms BKN.Five.Local.Artin.root_iff
#print axioms BKN.Five.Local.Artin.generate
#print axioms BKN.Five.Local.Artin.simple_unit
#print axioms BKN.Five.Local.Artin.simple_classification
#print axioms BKN.Five.Local.Artin.simple_no_twist
