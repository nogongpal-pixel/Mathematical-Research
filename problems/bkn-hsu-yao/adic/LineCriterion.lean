/-
Model ID: GPT-6 (exact ID unavailable)
A line criterion for all torus Artin representations.
The use of class field theory is isolated in three explicit
identities on a character assignment, including Frobenius normalization.
-/
import LineArtin

noncomputable section
namespace BKN.Five.Local.Artin
open Line
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000

def Compatible (τ : UnitDatum → Char) :=
  (∀ η, smooth η → ∀ w ∈ I, τ η w = τ (Line.normalized η) w) ∧
  (∀ η, smooth η → τ η geometric = η uniformizer * τ (Line.normalized η) geometric) ∧
  (∀ η, smooth η → τ (cancel η) = (τ (Line.normalized η))⁻¹)

variable {E : Type} [AddCommGroup E] [Module ℂ E]
variable (R : W →* Module.End ℂ E) {τ : UnitDatum → Char}

lemma fixed_eq {χ ψ : Char} (e : ∀ w ∈ I, χ w = ψ w) :
    fixed R χ = fixed R ψ := by
  ext v
  change (∀ w ∈ I, (χ w:ℂ) • R w v = v) ↔ (∀ w ∈ I, (ψ w:ℂ) • R w v = v)
  exact forall_congr' fun w => forall_congr' fun h => by rw [e w h]

theorem conjugate [FiniteDimensional ℂ E] {χ ψ : Char} {a : ℂˣ}
    (e : ∀ w ∈ I, χ w = ψ w) (fr : χ geometric = a * ψ geometric) (x : ℂ) :
    (D R χ).eval x = (D R ψ).eval ((a:ℂ)*x) := by
  let L := LinearEquiv.ofEq _ _ (fixed_eq R e)
  rw [det,det,← LinearMap.det_conj _ L]
  apply congrArg LinearMap.det
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change v.val - x • ((χ geometric:ℂ) • R geometric v.val) = v.val - ((a:ℂ)*x) • ((ψ geometric:ℂ) • R geometric v.val)
  rw [fr,Units.val_mul,mul_smul, mul_smul, smul_comm x (a:ℂ)]

theorem coherent [FiniteDimensional ℂ E] (ht : Compatible τ) : Coherent (family R τ) := by
  intro η hη x
  exact conjugate R (a := η uniformizer) (ht.1 η hη.2) (ht.2.1 _ hη.2) x

lemma reciprocal {θ : UnitDatum} (h : smooth θ) (ht : Compatible τ) {w : W} (hw : w ∈ I) :
    τ (cancel θ) w = (τ θ w)⁻¹ := by
  rw [ht.2.2 θ h,MonoidHom.inv_apply,ht.1 θ h _ hw]

def eigenSubgroup (μ : Char) (v : E) : Subgroup W where
  carrier := {w | R w v = (μ w:ℂ) • v}
  one_mem' := by simp
  mul_mem' := fun {u w} hu hw => by
    simp only [Set.mem_setOf_eq] at hu hw ⊢
    rw [map_mul,Module.End.mul_apply,hw,map_smul,hu,map_mul,Units.val_mul,mul_comm (μ u:ℂ),mul_smul]
  inv_mem' := by
    intro w hw
    simp only [Set.mem_setOf_eq] at hw ⊢
    have e := cancel_action R w v
    rw [hw,map_smul] at e
    rw [map_inv μ,Units.val_inv_eq_inv_val]
    exact (inv_smul_smul₀ (μ w).ne_zero (R w⁻¹ v)).symm.trans (congrArg ((μ w:ℂ)⁻¹ • ·) e)

variable {θ : UnitDatum}

lemma fixed_iff (ht : Compatible τ) (h : smooth θ) (v : E) :
    v ∈ fixed R (τ (cancel θ)) ↔ I ≤ eigenSubgroup R (τ θ) v := by
  have e (w : W) (hw : w ∈ I) : twist R (τ (cancel θ)) w v = v ↔ w ∈ eigenSubgroup R (τ θ) v := by
    change (τ (cancel θ) w:ℂ) • R w v = v ↔ R w v = (τ θ w:ℂ) • v
    rw [reciprocal h ht hw,Units.val_inv_eq_inv_val,inv_smul_eq_iff₀ (τ θ w).ne_zero]
  exact ⟨fun hv w hw => (e w hw).mp (hv w hw), fun hi w hw => (e w hw).mpr (hi hw)⟩

lemma frobenius_iff (ht : Compatible τ) (h : smooth θ) (v : E) :
    v = (θ uniformizer:ℂ)⁻¹ • twist R (τ (cancel θ)) geometric v ↔
    geometric ∈ eigenSubgroup R (τ θ) v := by
  change v = (θ uniformizer:ℂ)⁻¹ • ((τ (cancel θ) geometric:ℂ) • R geometric v) ↔
    R geometric v = (τ θ geometric:ℂ) • v
  rw [ht.2.2 _ h,MonoidHom.inv_apply,Units.val_inv_eq_inv_val,ht.2.1 _ h,Units.val_mul]
  rw [← mul_smul,← mul_inv, eq_comm, inv_smul_eq_iff₀ (mul_ne_zero (θ uniformizer).ne_zero (τ (Line.normalized θ) geometric).ne_zero)]

def Contains (μ : Char) : Prop := ∃ v : E, v ≠ 0 ∧ ∀ w, R w v = (μ w:ℂ) • v

variable [FiniteDimensional ℂ E]

lemma nonzero (κ : UnitDatum → Char) : Nonzero (family R κ) :=
  fun η _ => fun e => one_ne_zero ((unit_value R (κ η)).symm.trans e)

theorem criterion (ht : Compatible τ) (h : smooth θ) :
    (D R (τ (cancel θ))).eval (θ uniformizer:ℂ)⁻¹ = 0 ↔ Contains R (τ θ) := by
  rw [root_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [fixed_iff R ht h,frobenius_iff R ht h]
  exact ⟨fun e => generate _ e.1 e.2,fun e => ⟨fun w _ => e w,e _⟩⟩

theorem artin_twist (ht : Compatible τ) (θ : UnitDatum) :
    TwistInclusion {f | FullSpace (family R τ) f} θ ↔
    smooth θ ∧ Contains R (τ θ) :=
  (full_twist (coherent R ht) (nonzero R τ) θ).trans
    (and_congr_right fun h => criterion R ht h)

theorem artin_locality (ht : Compatible τ) {f : Fˣ → ℂ}
    (hf : FullSpace (family R τ) f) {g : F → ℂ} (hg : IsLocallyConstant g) :
    FullSpace (family R τ) (restriction g * f) :=
  full_locality (coherent R ht) (nonzero R τ) hf hg

theorem simple_both (hs : Simple R) (hd : Module.finrank ℂ E ≠ 1) (κ : UnitDatum → Char) :
    (∀ f, FullSpace (family R κ) f → ∀ g : F → ℂ, IsLocallyConstant g →
      FullSpace (family R κ) (restriction g * f)) ∧
    ¬∃ θ, TwistInclusion {f | FullSpace (family R κ) f} θ :=
  have h : Coherent (family R κ) := fun _ _ _ => by
    simp only [family,simple_unit R _ hs hd,Polynomial.eval_one]
  ⟨fun _ hf _ hg => full_locality h (nonzero R κ) hf hg,simple_no_twist R hs hd κ⟩

end BKN.Five.Local.Artin
#print axioms BKN.Five.Local.Artin.coherent
#print axioms BKN.Five.Local.Artin.criterion
#print axioms BKN.Five.Local.Artin.artin_twist
#print axioms BKN.Five.Local.Artin.artin_locality
#print axioms BKN.Five.Local.Artin.simple_both
