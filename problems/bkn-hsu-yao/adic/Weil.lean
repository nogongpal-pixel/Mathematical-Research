/- Model ID: GPT-6 (exact ID unavailable) -/
import Weyl

/-! Transport of the Artin determinant under the split-torus reciprocity description.
Only the image of inertia and the Frobenius coset enter the proof. -/
noncomputable section
namespace BKN.Five.Weil
open Binary Artin HY
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

structure Reciprocity (Γ : Type*) [Group Γ] where
  recMap : Γ →* Fˣ
  inertia : Subgroup Γ
  geom : Γ
  units : ∀ a : Fˣ, ‖(a:F)‖ = 1 ↔ ∃ w ∈ inertia, recMap w = a
  image : ∃ u : Fˣ, ‖(u:F)‖ = 1 ∧ recMap geom = uniformizer * u

variable {Γ : Type*} [Group Γ] (R : Reciprocity Γ)

/-- The abelian coordinate model is an instance of the two conditions. -/
def abelian : Reciprocity Fˣ where
  recMap := MonoidHom.id _
  inertia := {
    carrier := {a | ‖(a:F)‖ = 1}
    one_mem' := by simp
    mul_mem' := fun {a b} ha hb => (norm_mul (a:F) (b:F)).trans
      ((congrArg₂ (· * ·) ha hb).trans (one_mul _))
    inv_mem' := fun {a} ha => by
      change ‖(a:F)‖ = 1 at ha
      simp [ha] }
  geom := uniformizer
  units := by simp
  image := ⟨1,by simp, (mul_one _).symm⟩

def torusValue (τ : Datum) (q : Parameter) (w : Γ) : Parameter :=
  diagonalValues τ (R.recMap w) * q ^ (R.recMap w : F).valuation

private theorem restrict_coords (τ : Datum) (a : Fˣ) (c : Expo) :
    Split.character c (diagonalValues τ a) = τ (Split.cochar c a) := by
  simp only [Split.character, Split.cochar, diagonalValues, ← map_zpow, ← map_mul]
  simp

theorem all_characters (τ : Datum) (q : Parameter) (w : Γ) (c : Expo) :
    Split.character c (torusValue R τ q w) =
      τ (Split.cochar c (R.recMap w)) *
        Split.character c q ^ (R.recMap w : F).valuation := by
  change Split.charHom c (_ * _) = _
  rw [map_mul, map_zpow, ← restrict_coords]
  rfl

theorem unique (τ : Datum) (q : Parameter) (w : Γ) (p : Parameter)
    (h : ∀ c : Expo, Split.character c p =
      τ (Split.cochar c (R.recMap w)) *
        Split.character c q ^ (R.recMap w : F).valuation) :
    p = torusValue R τ q w := by
  have he (c : Expo) := (h c).trans (all_characters R τ q w c).symm
  exact Prod.ext (by simpa [Split.character, Split.eZ] using he Split.eZ)
    (Prod.ext (by simpa [Split.character, Split.eA] using he Split.eA)
      (by simpa [Split.character, Split.eB] using he Split.eB))

def lift (τ : Datum) (q : Parameter) : Γ →* Dual × Γ :=
  ((parameter τ q).comp R.recMap).prod (MonoidHom.id _)

def action (τ : Datum) (q : Parameter) : Γ →* Module.End ℂ V :=
  (Split.lgroup Γ).comp (lift R τ q)

theorem lift_eq (τ : Datum) (q : Parameter) (w : Γ) :
    lift R τ q w = (dualTorus (torusValue R τ q w),w) := rfl

def fixed (τ : Datum) (q : Parameter) : Submodule ℂ V where
  carrier := {p | ∀ w ∈ R.inertia, action R τ q w p = p}
  zero_mem' _ _ := map_zero _
  add_mem' hx hy w hw := (map_add _ _ _).trans (congrArg₂ (· + ·) (hx w hw) (hy w hw))
  smul_mem' a _ hx w hw := (map_smul _ _ _).trans (congrArg (a • ·) (hx w hw))

theorem fixed_eq (τ : Datum) (q : Parameter) : fixed R τ q = invariants τ q := by
  refine Submodule.ext fun p => ⟨fun hp a ha => ?_,fun hp w hw => ?_⟩
  · obtain ⟨w,hw,rfl⟩ := (R.units a).mp ha
    exact hp w hw
  · exact hp (R.recMap w) ((R.units _).mpr ⟨w,hw,rfl⟩)

theorem frob_eq (τ : Datum) (q : Parameter) (p : V) (hp : p ∈ invariants τ q) :
    action R τ q R.geom p = actionOf τ q uniformizer p := by
  obtain ⟨u,hu,he⟩ := R.image
  change actionOf τ q (R.recMap R.geom) p = _
  rw [he, map_mul, Module.End.mul_apply, hp u hu]

def frob (τ : Datum) (q : Parameter) : Module.End ℂ (fixed R τ q) :=
  (action R τ q R.geom).restrict (by
    rw [fixed_eq]
    intro p hp
    rw [frob_eq R τ q p hp]
    exact stable _ _ _ _ hp)

def inverse (τ : Datum) (q : Parameter) : ℂ :=
  euler (U:=fixed R τ q) (frob R τ q)


private theorem det_eq {X : Type} [AddCommGroup X] [Module ℂ X]
    (U U' : Submodule ℂ X) (h : U = U') (f : Module.End ℂ U) (g : Module.End ℂ U')
    (ha : ∀ (x : X) (hx : x ∈ U'), (f ⟨x,h.symm ▸ hx⟩).val = (g ⟨x,hx⟩).val) :
    euler f = euler g := by
  subst U'
  exact congrArg (euler (U:=U)) (LinearMap.ext fun p => Subtype.ext (ha p.val p.property))

theorem inverse_eq (τ : Datum) (q : Parameter) :
    inverse R τ q = Artin.inverseL τ q :=
  det_eq (fixed R τ q) (invariants τ q) (fixed_eq R τ q) (frob R τ q) (fr τ q)
    (frob_eq R τ q)

end BKN.Five.Weil
#print axioms BKN.Five.Weil.frob_eq
#print axioms BKN.Five.Weil.all_characters
#print axioms BKN.Five.Weil.unique
#print axioms BKN.Five.Weil.lift_eq
#print axioms BKN.Five.Weil.fixed_eq
#print axioms BKN.Five.Weil.inverse_eq
