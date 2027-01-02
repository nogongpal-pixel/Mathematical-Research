/-
Model ID: GPT-6 (exact ID unavailable)
Explicit p-adic character assignment over Q₅ with geometric
Frobenius convention. No class field theory axioms as inputs.
-/
import WeilDegree
import LineCriterion

noncomputable section
namespace BKN.Five.Local.Artin
open Line
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000

/-- Geometric Frobenius has degree one. The unit coordinate is
the action on roots of unity of five-power order. -/
def coordinate : W →* Fˣ where
  toFun w := uniformizer ^ (-power w) * asUnit w
  map_one' := by simp [(power_inertia _).mpr I.one_mem]
  map_mul' w u := by
    rw [power_mul,neg_add,zpow_add,map_mul,mul_mul_mul_comm]

def parameter (θ : UnitDatum) : Char := θ.comp coordinate

theorem valuation (w : W) : level (coordinate w) = -power w := by
  change level (uniformizer ^ (-power w) * asUnit w) = _
  rw [Line.mul,level_prime,(units _).mp (norm_unit w),add_zero]


theorem on_inertia (w : W) : coordinate w ∈ U ↔ w ∈ I :=
  (units _).trans (by rw [valuation,neg_eq_zero,power_inertia])

theorem on_geom : level (coordinate geometric) = 1 :=
  (valuation _).trans (by rw [power_geometric,neg_neg])

lemma on_units (η : UnitDatum) (w : W) (hw : w ∈ I) :
    parameter η w = parameter (Line.normalized η) w :=
  congrArg η (angular_id ((on_inertia w).mpr hw)).symm

lemma on_lift (η : UnitDatum) :
    parameter η geometric = η uniformizer * parameter (Line.normalized η) geometric := by
  change η (coordinate geometric) = η uniformizer * η (coordinate geometric / uniformizer ^ level (coordinate geometric))
  rw [on_geom,zpow_one,← map_mul,mul_div_cancel]

lemma cancel_normal (η : UnitDatum) : cancel η = (Line.normalized η)⁻¹ := by
  apply MonoidHom.ext
  intro z
  rw [cancel,inducing_apply,unitPart,zdegree, MonoidHom.inv_apply]
  change (η z / η uniformizer ^ level z)⁻¹ = (η (z / uniformizer ^ level z))⁻¹
  rw [map_div,map_zpow]

theorem compatibility : Compatible parameter :=
  ⟨fun η _ => on_units η, fun η _ => on_lift η, fun η _ =>
    (congrArg parameter (cancel_normal η)).trans rfl⟩

variable {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
variable (R : W →* Module.End ℂ E)

def space : Set (Fˣ → ℂ) := {f | FullSpace (family R parameter) f}

theorem locality {f : Fˣ → ℂ} (hf : f ∈ space R) {g : F → ℂ} (hg : IsLocallyConstant g) :
    restriction g * f ∈ space R := artin_locality R compatibility hf hg

theorem line_test (θ : UnitDatum) :
    TwistInclusion (space R) θ ↔ smooth θ ∧
      ∃ v : E, v ≠ 0 ∧ ∀ w : W, R w v = (θ (coordinate w):ℂ) • v :=
  artin_twist R compatibility θ

theorem twist_characterization {θ : UnitDatum} (hs : smooth θ) :
    input θ ∈ space R ↔ ∃ v : E, v ≠ 0 ∧ ∀ w : W, R w v = (θ (coordinate w):ℂ) • v :=
  have e := coherent R compatibility
  (full_iff e).trans (disc_suffices.symm.trans
    ((full_set e).symm ▸ (line_test R θ).trans (and_iff_right hs)))

end BKN.Five.Local.Artin

namespace BKN.Five.Local.Standard
open Line
abbrev actual := Artin.space weil

theorem actual_space (f : Fˣ → ℂ) :
    f ∈ actual ↔ IsLocallyConstant f ∧ HasCompactSupport f :=
  Artin.simple_classification weil weil_simple (by rw [dimension]; decide) Artin.parameter f

theorem actual_conclusions :
    (∀ f ∈ actual, ∀ g : F → ℂ, IsLocallyConstant g → Line.restriction g * f ∈ actual) ∧
    ¬ ∃ θ, TwistInclusion actual θ :=
  Artin.simple_both weil weil_simple (by rw [dimension]; decide) Artin.parameter

theorem actual_obstruction (θ : UnitDatum) : input θ ∉ actual :=
  no_disc Artin.parameter θ

end BKN.Five.Local.Standard

#print axioms BKN.Five.Local.Artin.valuation
#print axioms BKN.Five.Local.Artin.compatibility
#print axioms BKN.Five.Local.Artin.locality
#print axioms BKN.Five.Local.Artin.line_test
#print axioms BKN.Five.Local.Artin.twist_characterization
#print axioms BKN.Five.Local.Standard.actual_space
#print axioms BKN.Five.Local.Standard.actual_conclusions
#print axioms BKN.Five.Local.Standard.actual_obstruction
