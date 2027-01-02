/-
Model ID: GPT-6 (exact ID unavailable)
All scalar coefficients, one common positive cone for each absolute
convergence test and a Laurent-polynomial certificate on a positive
cone for the regularity test.
-/
import LineCone

noncomputable section
open MeasureTheory Filter Topology
namespace BKN.Five.Line
local instance : MeasurableSpace Fˣ := borel Fˣ
local instance : BorelSpace Fˣ := ⟨rfl⟩

def S1 (f : Fˣ → ℂ) : Prop :=
  ∀ η, Tempered η → ∃ C, Positive C ∧ ∀ c : ℂ, ∀ x : ℂˣ, Above C x →
    Integrable (fun z => c * integrand f η x z) dx

def S2 (D : Inverses) (f : Fˣ → ℂ) : Prop :=
  ∀ η, Tempered η → ∀ c : ℂ, ∃ C P, Positive C ∧ ∀ x : ℂˣ, Above C x →
    Integrable (fun z => c * integrand f η x z) dx ∧
    (D η).eval (x:ℂ) * (∫ z, c * integrand f η x z ∂dx) = evalAt x P

def Spectral (D : Inverses) (f : Fˣ → ℂ) :=
  IsLocallyConstant f ∧ UnitFinite f ∧ S1 f ∧ S2 D f ∧ Rapid f

variable {D : Inverses} {f : Fˣ → ℂ}

theorem FullReg.convergence (hr : FullReg D f) : S1 f := by
  intro η hη
  obtain ⟨_,_,_,h⟩ := hr η hη 1
  obtain ⟨C,hc,he⟩ := eventually_iff.mp h
  refine ⟨C,hc,fun c x hx => ?_⟩
  have hi := (he x hx).1
  simp only [one_mul] at hi
  exact hi.const_mul c


theorem FullReg.regularity (hr : FullReg D f) : S2 D f := by
  intro η hη c
  obtain ⟨s,p,j,h⟩ := hr η hη c
  obtain ⟨C,hc,he⟩ := eventually_iff.mp h
  obtain ⟨P,hP⟩ := sum_eval s p j
  exact ⟨C,P,hc,fun x hx => ⟨(he x hx).1,(he x hx).2.trans (hP x).symm⟩⟩

theorem S2.full (hr : S2 D f) : FullReg D f := by
  intro η hη c
  obtain ⟨C,P,hc,h⟩ := hr η hη c
  obtain ⟨N,Q,hQ⟩ := shift_eval P
  refine ⟨Q.support,fun n => Q.coeff n,fun n => (n:ℤ)-N,?_⟩
  apply eventually_iff.mpr
  refine ⟨C,hc,fun x hx => ⟨(h x hx).1,?_⟩⟩
  rw [(h x hx).2]
  have e : (1*(x:ℂ))^N * evalAt x P = Q.eval (1*(x:ℂ)) := by
    rw [one_mul,hQ]
  simpa only [one_zpow,one_mul,mul_one] using undo_shift Q N 1 1 (x:ℂ) (evalAt x P) one_ne_zero x.ne_zero e

theorem spectral_iff : Spectral D f ↔ FullSpace D f :=
  ⟨fun h => ⟨h.1,h.2.1,h.2.2.2.1.full,h.2.2.2.2⟩,fun h =>
    ⟨h.1,h.2.1,h.2.2.1.convergence,h.2.2.1.regularity,h.2.2.2⟩⟩

theorem spectral_set (D : Inverses) : {f | Spectral D f} = {f | FullSpace D f} :=
  Set.ext fun _ => spectral_iff

theorem spectral_locality (h : Coherent D) (hd : Nonzero D) (hf : Spectral D f)
    {g : F → ℂ} (hg : IsLocallyConstant g) :
    Spectral D (restriction g * f) :=
  spectral_iff.mpr (full_locality h hd (spectral_iff.mp hf) hg)

theorem spectral_twist (h : Coherent D) (hd : Nonzero D) (θ : UnitDatum) :
    TwistInclusion {f | Spectral D f} θ ↔
    smooth θ ∧ (D (cancel θ)).eval (θ uniformizer:ℂ)⁻¹ = 0 :=
  (congrArg (fun S => TwistInclusion S θ) (spectral_set D)).to_iff.trans
    (full_twist h hd θ)

end BKN.Five.Line
#print axioms BKN.Five.Line.FullReg.convergence
#print axioms BKN.Five.Line.S2.full
#print axioms BKN.Five.Line.spectral_iff
#print axioms BKN.Five.Line.spectral_locality
#print axioms BKN.Five.Line.spectral_twist
