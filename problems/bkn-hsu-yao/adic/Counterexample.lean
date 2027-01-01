/-
Model ID: GPT-6 (exact ID unavailable)
A compact test on the algebra points of the integral closure
obstructs the torus conditions of HY, for every smooth twist.
-/
import AlgebraPoints
import Weights
import Spectral
noncomputable section
namespace BKN.Five.HY
open Filter Topology Binary

def diagonalValues (τ : Datum) (a : Fˣ) : Parameter :=
  (τ (a,1,1), τ (1,a,1), τ (1,1,a))

def action (q : Parameter) : Matrix Slots Slots ℂ :=
  Binary.frobenius q.1 q.2.1 q.2.2

def invariantLine (τ : Datum) (i : Slots) : Prop :=
  ∀ a : Fˣ, ‖(a:F)‖ = 1 → action (diagonalValues τ a) i i = 1

open Classical in
def eulerBlocks {α β : Type} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
    (f : α → ℂ) (g : β → ℂ) (test : α ⊕ β → Prop) : ℂ :=
  (1 - Matrix.diagonal (Sum.elim f g) *
    Matrix.diagonal (fun i => if test i then (1:ℂ) else 0)).det

lemma euler_const {α β : Type} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
    (f : α → ℂ) (g : β → ℂ) (P : Prop) :
    eulerBlocks f g (fun _ => P) = projected f g P := by
  by_cases h : P <;> simp only [eulerBlocks,projected,h,if_true,if_false,Matrix.diagonal_one,
    Matrix.diagonal_zero]

/-- Use the three component characters at 5 and at inertia,
with the unramified parameter and the projection onto inertia invariants. -/
def inverseFactor (τ : Datum) (q : Parameter) : ℂ :=
  let a := diagonalValues τ uniformizer * q
  eulerBlocks (eigen 1 a.1 a.2.1) (eigen 2 a.1 a.2.2) (invariantLine τ)

theorem invariant_iff (ω : UnitDatum) (i : Slots) :
    invariantLine (inflate ω) i ↔ unitTrivial ω := by
  unfold invariantLine unitTrivial
  have he (a : Fˣ) : diagonalValues (inflate ω) a = (ω a,1,1) := by
    change (ω a,ω 1,ω 1) = _
    rw [map_one]
  simp only [he,action,Binary.frobenius,Matrix.diagonal_apply_eq,Units.val_one]
  cases i <;> simp [eigen_eq]

theorem inverse_eq {ω : UnitDatum} (hω : AllowedDatum ω) (q : Parameter) :
    inverseFactor (inflate ω) q = tateProduct ω q.1 q.2.1 q.2.2 := by
  have he : diagonalValues (inflate ω) uniformizer = 1 := by
    change (ω uniformizer,ω 1,ω 1) = _
    rw [hω.2.2,map_one]
    rfl
  have hi : invariantLine (inflate ω) = fun _ => unitTrivial ω :=
    funext fun i => propext (invariant_iff ω i)
  simp only [inverseFactor,he,one_mul,hi,euler_const]
  exact determinant_eq_tate hω (q.1:ℂ) (q.2.1:ℂ) (q.2.2:ℂ) q.2.1.ne_zero q.2.2.ne_zero

def BorelTests (f : G → ℂ) : Prop := S1 f ∧ S2 inverseFactor f

theorem borel_implies_minimal {f : G → ℂ} (hf : BorelTests f) : MinimalLevi f :=
  specialize (fun _ hω => inverse_eq hω) hf.1 hf.2

def Test (f : AlgebraPoint → ℂ) : Prop :=
  HasCompactSupport f ∧ ∀ p, ∀ᶠ q in 𝓝 p, f q = f p

theorem single_counterexample :
    Test algebraIndicator ∧
      ∀ χ : Character, SmoothTwist χ →
        ¬ BorelTests (twist χ (algebraIndicator ∘ algebraMapPoint)) := by
  obtain ⟨hc,hl,ht⟩ := algebraObstruction
  exact ⟨⟨hc,hl⟩, fun χ hs h => ht χ hs (borel_implies_minimal h)⟩

theorem no_twist :
    ¬ ∃ χ : Character, SmoothTwist χ ∧
      ∀ f : AlgebraPoint → ℂ, Test f → BorelTests (twist χ (f ∘ algebraMapPoint)) := by
  rintro ⟨χ,hs,h⟩
  exact single_counterexample.2 χ hs (h _ single_counterexample.1)

end BKN.Five.HY
#print axioms BKN.Five.HY.inverse_eq
#print axioms BKN.Five.HY.single_counterexample
#print axioms BKN.Five.HY.no_twist
