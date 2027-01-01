/-
Model ID: GPT-6 (exact ID unavailable)
S1 and S2 restricted to the Borel, with all unitary torus data.
-/
import Cone
noncomputable section
namespace BKN.Five.HY
open MeasureTheory Filter Topology
local instance : MeasurableSpace G := borel G
local instance : BorelSpace G := ⟨rfl⟩

def matrixCoeff (τ : Datum) (q : Parameter) (v w : G → ℂ) (g : G) : ℂ :=
  ∫ k, extend τ q v (k*g) * extend τ⁻¹ q⁻¹ w k ∂compactHaar

lemma coefficient_eq {ω : UnitDatum} {V W : SectionFamily} (h : AdmissiblePair ω V W)
    (q : Parameter) :
    matrixCoeff (inflate ω) q (V 1 1 1) (W 1 1 1) = coefficient V W q.1 q.2.1 q.2.2 := by
  funext g
  unfold matrixCoeff coefficient
  congr 1
  funext k
  exact congrArg₂ (· * ·) (extend_any h q (k*g) (chooseBK _)).1 (extend_any h q k (chooseBK _)).2

def S1 (f : G → ℂ) : Prop :=
  ∀ τ : Datum, UnitarySmooth τ → ∃ C : Set RealTorus, C2 C ∧
    ∀ v w, CompactVector τ v → CompactVector τ⁻¹ w →
    ∀ q : Parameter, realPart q ∈ C →
      Integrable (fun g => f g * matrixCoeff τ q v w g) groupHaar

/-- Regularity of Z/L on an initial cone. D is the inverse L-factor. -/
def S2 (D : Datum → Parameter → ℂ) (f : G → ℂ) : Prop :=
  ∀ τ : Datum, UnitarySmooth τ →
    ∀ v w, CompactVector τ v → CompactVector τ⁻¹ w →
    ∃ C : Set RealTorus, C2 C ∧ ∃ P : Regular, ∀ q : Parameter, realPart q ∈ C →
      (∫ g, f g * matrixCoeff τ q v w g ∂groupHaar) * D τ q = evalAt q P

theorem specialize {D : Datum → Parameter → ℂ}
    (hD : ∀ ω, AllowedDatum ω → ∀ q : Parameter,
      D (inflate ω) q = tateProduct ω q.1 q.2.1 q.2.2)
    {f : G → ℂ} (h₁ : S1 f) (h₂ : S2 D f) : MinimalLevi f := by
  intro ω hω V W h
  have hτ := inflate_valid hω
  obtain ⟨hv,hw⟩ := compact_pair h
  obtain ⟨C,hC,hint⟩ := h₁ _ hτ
  obtain ⟨C',hC',P,hP⟩ := h₂ _ hτ _ _ hv hw
  obtain ⟨s,p,hp⟩ := regular_expansion P
  refine ⟨s,p,fun Y Z => ?_⟩
  filter_upwards [punctured hC, punctured hC', eventually_mem_nhdsWithin] with X hx hx' hn
  change X ≠ 0 at hn
  let q : Parameter :=
    (Units.mk0 X hn,Units.mk0 Y (Circle.coe_ne_zero _),Units.mk0 Z (Circle.coe_ne_zero _))
  have hq : realPart q = (‖X‖,1,1) := by
    change (‖X‖, ‖(Y:ℂ)‖, ‖(Z:ℂ)‖) = _
    rw [Circle.norm_coe,Circle.norm_coe]
  have a := hint _ _ hv hw q (hq.symm ▸ hx)
  have b := hP q (hq.symm ▸ hx')
  rw [coefficient_eq h] at a
  rw [coefficient_eq h,hD ω hω,hp] at b
  exact ⟨a,b⟩
end BKN.Five.HY
#print axioms BKN.Five.HY.specialize
