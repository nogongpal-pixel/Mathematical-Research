/- Model ID: GPT-6 (exact ID unavailable) -/
import Weil

/-! An indexed spectral definition. The torus rows are fixed and all
additional spectral data are arbitrary. Regular continuation of Z/L is
expressed by agreeing with a regular function on an initial cone. -/
noncomputable section
namespace BKN.Five.Spectral
open MeasureTheory Filter Topology HY Highest
local instance : MeasurableSpace G := borel G
local instance : BorelSpace G := ⟨rfl⟩
set_option maxHeartbeats 800000

structure Row where
  family : Type
  parameters : Type
  realSpace : Type
  re : parameters → realSpace
  cone : Set realSpace → Prop
  coeff : family → parameters → G → ℂ
  invL : parameters → ℂ
  regular : Set (parameters → ℂ)

def absolute (r : Row) (f : G → ℂ) : Prop :=
  ∃ C, r.cone C ∧ ∀ v q, r.re q ∈ C →
    Integrable (fun g => f g * r.coeff v q g) groupHaar

def continuation (r : Row) (f : G → ℂ) : Prop :=
  ∀ v, ∃ C, r.cone C ∧ ∃ P ∈ r.regular, ∀ q, r.re q ∈ C →
    (∫ g, f g * r.coeff v q g ∂groupHaar) * r.invL q = P q

def logs (x : RealTorus) : RealTorus :=
  (Real.log x.1, Real.log x.2.1, Real.log x.2.2)

def C1 (C : Set RealTorus) : Prop :=
  ∃ (x : RealTorus) (O : Set RealTorus), O.Nonempty ∧ IsOpen O ∧
    (∀ r : ℝ, 0 < r → ∀ y ∈ O, r • y ∈ O) ∧
    ∀ q : Parameter, realPart q ∈ C ↔ logs (realPart q) - x ∈ O

abbrev TorusData := {τ : Datum // UnitarySmooth τ}
abbrev Pairs (τ : Datum) :=
  {s : (G → ℂ) × (G → ℂ) // CompactVector τ s.1 ∧ CompactVector τ⁻¹ s.2}

variable {Γ : Type*} [Group Γ] (R : Weil.Reciprocity Γ)

def borelRow (τ : TorusData) : Row where
  family := Pairs τ.val
  parameters := Parameter
  realSpace := RealTorus
  re := realPart
  cone C := C1 C ∧ C2 C
  coeff s q g := matrixCoeff τ.val q s.val.1 s.val.2 g
  invL := Weil.inverse R τ.val
  regular := Set.range (fun P : Regular => fun q => evalAt q P)

/-- Any system of extra test families, including the empty one. -/
def rows (extra : Set Row) : Set Row := Set.range (borelRow R) ∪ extra

theorem to_absolute {extra : Set Row} {f : G → ℂ}
    (h : ∀ r ∈ rows R extra, absolute r f) : S1 f := by
  intro τ hτ
  obtain ⟨C,hC,hf⟩ := h (borelRow R ⟨τ,hτ⟩) (.inl ⟨_,rfl⟩)
  exact ⟨C,hC.2,fun v w hv hw => hf ⟨(v,w),hv,hw⟩⟩

theorem to_regular {extra : Set Row} {f : G → ℂ}
    (h : ∀ r ∈ rows R extra, continuation r f) : S2 Artin.inverseL f := by
  intro τ hτ v w hv hw
  obtain ⟨C,hC,_,⟨P,rfl⟩,hP⟩ := h (borelRow R ⟨τ,hτ⟩) (.inl ⟨_,rfl⟩) ⟨(v,w),hv,hw⟩
  refine ⟨C,hC.2,P,fun q hq => ?_⟩
  rw [← Weil.inverse_eq R]
  exact hP _ hq

def locallyConstant {X : Type} [TopologicalSpace X] (f : X → ℂ) : Prop :=
  ∀ x, ∀ᶠ y in 𝓝 x, f y = f x

def Kfinite (f : G → ℂ) : Prop :=
  Module.Finite ℂ (Submodule.span ℂ
    {v : G → ℂ | ∃ a b : G, K a ∧ K b ∧ v = fun x => f (a*x*b)})

def smooth (f : G → ℂ) : Prop := locallyConstant f ∧ Kfinite f

def Xi (g : G) : ℂ := matrixCoeff 1 1 (fun _ => 1) (fun _ => 1) g

/-- Use any prescribed log-norm. The argument will be uniform in this choice. -/
def HC (height : G → ℝ) (f : G → ℂ) : Prop :=
  smooth f ∧ ∀ n : ℕ, ∃ C : ℝ, ∀ g : G, ‖f g‖ * (‖Xi g‖)⁻¹ * height g ^ n ≤ C

def shifted (r : ℝ) (f : G → ℂ) (g : G) : ℂ :=
  ((‖(g.1 : F)‖ ^ r : ℝ) : ℂ) * f g

def schwartz (extra : Set Row) (height : G → ℝ) : Set (G → ℂ) :=
  {f | smooth f ∧ (∀ r ∈ rows R extra, absolute r f) ∧
    (∀ r ∈ rows R extra, continuation r f) ∧
    ∀ᶠ s in atTop, HC height (shifted s f)}

def SES : Set (G → ℂ) :=
  {f | ∃ t : ClosedPoints → ℂ, HasCompactSupport t ∧ locallyConstant t ∧
    t ∘ matrixPoint = f}

def witness := test ∘ matrixPoint

theorem witness_eq : witness = testFn :=
  test_restrict.trans (algebra_restriction.trans normalIndicator_eq)

theorem witness_mem : witness ∈ SES :=
  ⟨test,Artin.obstruction.2.2.1,Artin.obstruction.2.2.2.1,rfl⟩

theorem at_one : witness 1 = 1 := by
  rw [witness_eq, testFn]
  apply Set.indicator_of_mem
  exact (box_iff_nat _).mpr ⟨0, by simp,0,0,by decide,kOne.2.1.1,kOne.2.2.1⟩

/-- Smoothness of a successful twist would already follow from this one test. -/
theorem automatic_smooth (χ : Character) (h : locallyConstant (twist χ witness)) :
    SmoothTwist χ := by
  have he : ∀ᶠ g in 𝓝 (1:G), witness g = witness 1 :=
    (matrix_embedding.continuous.tendsto 1).eventually
      (Artin.obstruction.2.2.2.1 (matrixPoint 1))
  filter_upwards [he, h 1] with g hg ht
  apply Units.ext
  simpa only [twist,hg,at_one,map_one,mul_one] using ht

theorem failure (extra : Set Row) (height : G → ℝ) (χ : Character) :
    twist χ witness ∉ schwartz R extra height :=
  fun h => Artin.obstruction.2.2.2.2 χ (automatic_smooth χ h.1.1)
    ⟨to_absolute R h.2.1,to_regular R h.2.2.1⟩

/-- A single witness works even when choices depend on the twist. -/
theorem simultaneous :
    ∃ f ∈ SES, ∀ (extra : Set Row) (height : G → ℝ) (χ : Character),
      twist χ f ∉ schwartz R extra height :=
  ⟨witness,witness_mem,failure R⟩

def inclusion (S : Set (G → ℂ)) (χ : Character) : Prop :=
  SES ⊆ twist χ '' S

theorem inverse_twist (χ : Character) (f : G → ℂ) :
    twist χ⁻¹ (twist χ f) = f := by
  funext g
  simp [twist]

theorem no_inclusion (extra : Set Row) (height : G → ℝ) :
    ¬ ∃ χ : Character, inclusion (schwartz R extra height) χ := by
  rintro ⟨χ,h⟩
  obtain ⟨f,hf,he⟩ := h witness_mem
  apply failure R extra height χ⁻¹
  rwa [← he, inverse_twist]

/-- No central-character choice, even after an arbitrary restriction on the
allowed characters. The target is the parametrized spectral space above. -/
theorem no_unique (extra : Set Row) (height : G → ℝ) (allowed : Set Character) :
    ¬ ∃! χ : Character, χ ∈ allowed ∧ inclusion (schwartz R extra height) χ :=
  fun ⟨χ,h,_⟩ => no_inclusion R extra height ⟨χ,h.2⟩

theorem abelian_case (extra : Set Row) (height : G → ℝ) :
    ¬ ∃ χ : Character, inclusion (schwartz Weil.abelian extra height) χ :=
  no_inclusion Weil.abelian extra height

end BKN.Five.Spectral
#print axioms BKN.Five.Spectral.to_absolute
#print axioms BKN.Five.Spectral.to_regular
#print axioms BKN.Five.Spectral.automatic_smooth
#print axioms BKN.Five.Spectral.simultaneous
#print axioms BKN.Five.Spectral.no_inclusion
#print axioms BKN.Five.Spectral.no_unique
#print axioms BKN.Five.Spectral.abelian_case
