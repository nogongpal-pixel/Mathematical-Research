/-
Model ID: GPT-6 (exact ID unavailable)
A finite-image irreducible two-dimensional Weil representation.
All its one-dimensional twists have zero inertia invariants.
-/
import CubicWeil
import RankOneTest
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

noncomputable section
namespace BKN.Five.Local.Standard
open Module
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 140000

abbrev Three := Fin 3 → ℂ

def total : Module.Dual ℂ Three where
  toFun v := ∑ i, v i
  map_add' v w := Finset.sum_add_distrib
  map_smul' c v := by simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]

abbrev V := LinearMap.ker total

theorem dimension : finrank ℂ V = 2 := by
  have ht : total ≠ 0 := by
    intro h
    have e := DFunLike.congr_fun h (1:Three)
    change (∑ _ : Fin 3, (1:ℂ)) = 0 at e
    norm_num at e
  have e := Dual.finrank_ker_add_one_of_ne_zero ht
  rw [finrank_pi, Fintype.card_fin] at e
  exact Nat.add_right_cancel (m := 1) e

def σ : S →* Module.End ℂ V where
  toFun q :=
    { toFun := fun v => ⟨fun i => v.val (q.symm i), (q.symm.sum_comp v.val).trans v.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun _ => rfl
  map_mul' _ _ := LinearMap.ext fun _ => rfl

theorem cycle_fixed (v : V) (h : σ r v = v) : v = 0 := by
  have h₀ : v.val 2 = v.val 0 := congrArg (fun w : V => w.val 0) h
  have h₁ : v.val 0 = v.val 1 := congrArg (fun w : V => w.val 1) h
  have es : ∑ i, v.val i = 0 := v.property
  rw [Fin.sum_univ_three, h₀, ← h₁] at es
  have e : v.val 0 = 0 := by
    linear_combination es / 3
  refine Subtype.ext (funext fun i => ?_)
  change v.val i = 0
  fin_cases i
  · exact e
  · exact h₁.symm.trans e
  · exact h₀.trans e

theorem simple (U : Submodule ℂ V)
    (h : ∀ q : S, ∀ v ∈ U, σ q v ∈ U) : U = ⊥ ∨ U = ⊤ := by
  by_cases he : U = ⊥
  · exact Or.inl he
  right
  by_contra hne
  have hd : finrank ℂ U = 1 := by
    have lo := Submodule.one_le_finrank_iff.mpr he
    have hi := Submodule.finrank_lt hne
    rw [dimension] at hi
    omega
  obtain ⟨u,hu,hne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
  let v : U := ⟨u,hu⟩
  have hv : v ≠ 0 := fun e => hne0 (congrArg Subtype.val e)
  have sp := (finrank_eq_one_iff_of_nonzero' (K := ℂ) v hv).mp hd
  have scales (q : S) : ∃ c : ℂ, c • v.val = σ q v.val := by
    obtain ⟨c,hc⟩ := sp ⟨σ q v.val,h q v.val v.property⟩
    exact ⟨c,congrArg Subtype.val hc⟩
  obtain ⟨a,ha⟩ := scales r
  obtain ⟨b,hb⟩ := scales t
  have e : σ r (σ t v.val) = σ t (σ r v.val) := by
    rw [← hb,← ha,map_smul,map_smul,← ha,← hb,smul_comm]
  have rot : σ r (σ (r*t) v.val) = σ (r*t) v.val := by
    rw [← Module.End.mul_apply,← map_mul, show r * (r*t) = t*r by decide, map_mul,map_mul]
    exact e.symm
  have z := cycle_fixed _ rot
  have ez := congrArg (σ (r*t)⁻¹) z
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,Module.End.one_apply,map_zero] at ez
  exact hv (Subtype.ext ez)

def weil : W →* Module.End ℂ V := σ.comp quotient

theorem smooth : IsLocallyConstant (fun w : W => weil w) :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun w =>
    ((IsLocallyConstant.iff_eventually_eq _).mp continuous_quotient w).mono
      fun _ h => congrArg σ h

theorem finite_image : (Set.range weil).Finite :=
  (Set.finite_range σ).subset fun _ ⟨w,h⟩ => ⟨quotient w,h⟩

theorem weil_simple (U : Submodule ℂ V)
    (h : ∀ w : W, ∀ v ∈ U, weil w v ∈ U) : U = ⊥ ∨ U = ⊤ :=
  simple U fun q =>
    let ⟨w,e⟩ := onto q
    fun v hv => (congrArg (fun p => σ p v) e) ▸ h w v hv

/-- The L-representation. The dual torus acts by its standard character. -/
def ρ : ℂˣ × W →* Module.End ℂ V where
  toFun g := (g.1:ℂ) • weil g.2
  map_one' := by simp
  map_mul' g h := by
    simp only [Prod.fst_mul,Prod.snd_mul,Units.val_mul,map_mul,mul_smul,smul_mul_assoc,mul_smul_comm]
    exact smul_comm _ _ _

theorem grading (z : ℂˣ) : ρ (z,1) = (z:ℂ) • (1 : Module.End ℂ V) :=
  congrArg ((z:ℂ) • ·) (map_one weil)

theorem restriction (w : W) : ρ (1,w) = weil w := one_smul ℂ _

theorem irreducible (U : Submodule ℂ V)
    (h : ∀ g, ∀ v ∈ U, ρ g v ∈ U) : U = ⊥ ∨ U = ⊤ :=
  weil_simple U fun w v hv => (congrArg (fun l : Module.End ℂ V => l v) (restriction w)) ▸
    h (1,w) v hv

abbrev LineChar := W →* ℂˣ
def twist (χ : LineChar) : W →* Module.End ℂ V :=
  ρ.comp (χ.prod (MonoidHom.id _))

theorem twist_apply (χ : LineChar) (w : W) : twist χ w = (χ w:ℂ) • σ (quotient w) := rfl

def fixedSubspace (χ : LineChar) : Submodule ℂ V where
  carrier := {v | ∀ w ∈ I, twist χ w v = v}
  zero_mem' := fun _ _ => map_zero _
  add_mem' hx hy w hw := (map_add _ _ _).trans (congrArg₂ (· + ·) (hx w hw) (hy w hw))
  smul_mem' c _ hx w hw := (map_smul _ _ _).trans (congrArg (c • ·) (hx w hw))

theorem vanish (χ : LineChar) (v : V) (hv : v ∈ fixedSubspace χ) : v = 0 := by
  obtain ⟨s,hs,hr,ht⟩ := commutation
  have e := hv s hs
  rw [twist_apply, ht χ, Units.val_one, one_smul, hr] at e
  exact cycle_fixed v e

instance singleton (χ : LineChar) : Subsingleton (fixedSubspace χ) :=
  ⟨fun v w => Subtype.ext ((vanish χ v v.property).trans (vanish χ w w.property).symm)⟩

theorem stable (χ : LineChar) (w : W) (v : V) (hv : v ∈ fixedSubspace χ) :
    twist χ w v ∈ fixedSubspace χ :=
  have eq : twist χ w v = 0 := (congrArg (twist χ w) (vanish χ v hv)).trans (map_zero _)
  eq.symm ▸ (fixedSubspace χ).zero_mem

def operator (χ : LineChar) : Module.End ℂ (fixedSubspace χ) :=
  (twist χ geometric).restrict (stable χ geometric)

/-- det(1-X Fr_geom | (χ ⊗ σ)^I). -/
def inverseFactor (χ : LineChar) : Polynomial ℂ :=
  let b := finBasis ℂ (fixedSubspace χ)
  (LinearMap.toMatrix b b (operator χ)).charpolyRev

theorem constant_one (χ : LineChar) : inverseFactor χ = 1 :=
  have e := finrank_zero_of_subsingleton (R := ℂ) (M := ↥(fixedSubspace χ))
  letI : IsEmpty (Fin (finrank ℂ (fixedSubspace χ))) := ⟨fun i => Nat.not_lt_zero i.val
    (lt_of_lt_of_eq i.isLt e)⟩
  Matrix.det_isEmpty

theorem determinant (χ : LineChar) (x : ℂ) :
    let b := finBasis ℂ (fixedSubspace χ)
    (1 - x • LinearMap.toMatrix b b (operator χ)).det = (1:ℂ) :=
  have e := finrank_zero_of_subsingleton (R := ℂ) (M := ↥(fixedSubspace χ))
  letI : IsEmpty (Fin (finrank ℂ (fixedSubspace χ))) := ⟨fun i => Nat.not_lt_zero i.val
    (lt_of_lt_of_eq i.isLt e)⟩
  Matrix.det_isEmpty

/-- No compatibility between the choices of characters is needed. -/
def inverses (τ : UnitDatum → LineChar) : Line.Inverses := fun ω => inverseFactor (τ ω)

theorem counterexample (τ : UnitDatum → LineChar) {A : Set (Fˣ → ℂ)}
    (ha : ∀ f ∈ A, IsLocallyConstant f ∧ Line.Reg (inverses τ) f) :
    ¬∃ θ, Line.TwistInclusion A θ :=
  Line.no_twist (D := inverses τ) (fun _ => constant_one _) ha

theorem disc_fails (τ : UnitDatum → LineChar) (θ : UnitDatum) :
    ¬ (IsLocallyConstant (Line.input θ) ∧ Line.Reg (inverses τ) (Line.input θ)) :=
  fun ⟨h,r⟩ =>
    have e := Line.obstruction h r
    have eq : inverses τ (Line.cancel θ) = 1 := constant_one _
    one_ne_zero ((Polynomial.eval_one (x := (θ uniformizer:ℂ)⁻¹)).symm.trans
      ((congrArg (Polynomial.eval _) eq.symm).trans e))

end BKN.Five.Local.Standard
#print axioms BKN.Five.Local.Standard.dimension
#print axioms BKN.Five.Local.Standard.smooth
#print axioms BKN.Five.Local.Standard.finite_image
#print axioms BKN.Five.Local.Standard.grading
#print axioms BKN.Five.Local.Standard.restriction
#print axioms BKN.Five.Local.Standard.irreducible
#print axioms BKN.Five.Local.Standard.vanish
#print axioms BKN.Five.Local.Standard.determinant
#print axioms BKN.Five.Local.Standard.constant_one
#print axioms BKN.Five.Local.Standard.disc_fails
#print axioms BKN.Five.Local.Standard.counterexample
