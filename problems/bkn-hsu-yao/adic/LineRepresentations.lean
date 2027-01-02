/-
Model ID: GPT-6 (exact ID unavailable)
The two tests with all smooth admissible irreducible isometric
representations, vectors and duals, and Laurent coordinate ring.
-/
import LineSchur
import LineSpectral

noncomputable section
open MeasureTheory
namespace BKN.Five.Line
local instance : MeasurableSpace Fˣ := borel Fˣ
local instance : BorelSpace Fˣ := ⟨rfl⟩

def MatrixTests (D : Inverses) (f : Fˣ → ℂ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E],
  ∀ π : Action E, Admissible π → ∃ η, Tempered η ∧ ActsBy π η ∧
    (∃ C, Positive C ∧ ∀ (v : E) (ℓ : Module.Dual ℂ E) (x : ℂˣ), Above C x →
      Integrable (zeta f π v ℓ x) dx) ∧
    (∀ (v : E) (ℓ : Module.Dual ℂ E), ∃ C P, Positive C ∧ ∀ x : ℂˣ, Above C x →
      Integrable (zeta f π v ℓ x) dx ∧
      (D η).eval (x:ℂ) * (∫ z, zeta f π v ℓ x z ∂dx) = evalAt x P)

def MatrixSpace (D : Inverses) (f : Fˣ → ℂ) :=
  IsLocallyConstant f ∧ UnitFinite f ∧ MatrixTests D f ∧ Rapid f

variable {D : Inverses} {f : Fˣ → ℂ}

theorem FullReg.matrices (hr : FullReg D f) : MatrixTests D f := by
  intro E _ _ _ π h
  obtain ⟨η,hη,e⟩ := h.character
  obtain ⟨C,hC,b⟩ := hr.convergence η hη
  refine ⟨η,hη,e,⟨C,hC,fun v ℓ x hx => ?_⟩,fun v ℓ => ?_⟩
  · rw [zeta_eq e]
    exact b (ℓ v) x hx
  obtain ⟨C₁,P,h₁,hp⟩ := hr.regularity η hη (ℓ v)
  refine ⟨C₁,P,h₁,fun x hx => ?_⟩
  rw [zeta_eq e]
  exact hp x hx

theorem MatrixTests.spectral (hr : MatrixTests D f) : S2 D f := by
  intro η hη c
  obtain ⟨ω,_,hw,_,h⟩ := hr ℂ (scalarAction η) (scalar_admissible hη)
  have he := hw.unique (scalar_by η)
  subst ω
  obtain ⟨C,P,hC,hP⟩ := h c LinearMap.id
  refine ⟨C,P,hC,fun x hx => ?_⟩
  have a := hP x hx
  rw [zeta_eq hw] at a
  exact a

theorem matrix_iff : MatrixSpace D f ↔ FullSpace D f :=
  ⟨fun h => ⟨h.1,h.2.1,h.2.2.1.spectral.full,h.2.2.2⟩,
    fun h => ⟨h.1,h.2.1,h.2.2.1.matrices,h.2.2.2⟩⟩

theorem matrix_set (D : Inverses) : {f | MatrixSpace D f} = {f | FullSpace D f} :=
  Set.ext fun _ => matrix_iff

theorem matrix_locality (h : Coherent D) (hd : Nonzero D) (hf : MatrixSpace D f)
    {g : F → ℂ} (hg : IsLocallyConstant g) :
    MatrixSpace D (restriction g * f) :=
  matrix_iff.mpr (full_locality h hd (matrix_iff.mp hf) hg)

theorem matrix_twist (h : Coherent D) (hd : Nonzero D) (θ : UnitDatum) :
    TwistInclusion {f | MatrixSpace D f} θ ↔
    smooth θ ∧ (D (cancel θ)).eval (θ uniformizer:ℂ)⁻¹ = 0 :=
  (congrArg (fun S => TwistInclusion S θ) (matrix_set D)).to_iff.trans (full_twist h hd θ)

end BKN.Five.Line
#print axioms BKN.Five.Line.FullReg.matrices
#print axioms BKN.Five.Line.MatrixTests.spectral
#print axioms BKN.Five.Line.matrix_iff
#print axioms BKN.Five.Line.matrix_locality
#print axioms BKN.Five.Line.matrix_twist
