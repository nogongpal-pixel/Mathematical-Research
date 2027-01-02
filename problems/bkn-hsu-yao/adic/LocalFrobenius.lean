/-
Model ID: GPT-6 (exact ID unavailable)
Construct an arithmetic Frobenius in the absolute Galois group of Q₅.
Lift residue Frobenius from the integral closure by the profinite
stabilizer theorem. Deduce its action on every prime-to-5 root of unity.
-/
import Haar
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Invariant.Profinite

noncomputable section
open scoped Topology
open Filter
namespace BKN.Five.Local

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

abbrev R := ℤ_[5]
abbrev L := AlgebraicClosure F
abbrev B := integralClosure R L
abbrev Γ := L ≃ₐ[F] L

local instance : MulSemiringAction Γ B := IsIntegralClosure.MulSemiringAction R F L B
local instance : TopologicalSpace B := ⊥
local instance : DiscreteTopology B := ⟨rfl⟩

local instance : SMulCommClass Γ R B :=
  ⟨fun σ r b => map_smul (galRestrict R F L B σ) r b⟩

lemma action (σ : Γ) (b : B) : ((σ • b : B):L) = σ (b:L) :=
  algebraMap_galRestrict_apply R σ b

local instance : Algebra.IsInvariant R B Γ := by
  refine ⟨fun b hb => ?_⟩
  have hf : (b:L) ∈ IntermediateField.fixedField (⊤ : Subgroup Γ) := by
    rintro ⟨σ,_⟩
    exact (action σ b).symm.trans (congrArg (fun y : B => (y:L)) (hb σ))
  rw [InfiniteGalois.fixedField_bot,IntermediateField.mem_bot] at hf
  obtain ⟨k,hk⟩ := hf
  have hi : IsIntegral R (algebraMap F L k) := hk.symm ▸ (show IsIntegral R (b:L) from b.property)
  obtain ⟨y,rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ((isIntegral_algebraMap_iff (algebraMap F L).injective).mp hi)
  exact ⟨y, Subtype.ext ((IsScalarTower.algebraMap_apply R F L y).trans hk)⟩

open IntermediateField in
theorem fixes (x : L) : ∀ᶠ σ : Γ in 𝓝 1, σ x = x :=
  (krullTopology_mem_nhds_one_iff F L _).mpr
    ⟨adjoin F {x}, adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x),
     fun σ h => (mem_fixingSubgroup_iff _ σ).mp h x (mem_adjoin_simple_self _ _)⟩

theorem nearby (g : Γ) (x : L) : ∀ᶠ σ : Γ in 𝓝 g, σ x = g x := by
  have h : Tendsto (fun σ : Γ => g⁻¹ * σ) (𝓝 g) (𝓝 1) := inv_mul_cancel g ▸
    (continuous_const.mul continuous_id : Continuous (fun σ : Γ => g⁻¹ * σ)).tendsto g
  filter_upwards [h.eventually (fixes x)] with σ hσ
  exact (congrArg (fun f : Γ => f x) (mul_inv_cancel_left g σ)).symm.trans (congrArg g hσ)

local instance : ContinuousSMul Γ B := by
  refine ⟨continuous_iff_continuousAt.mpr fun p => ?_⟩
  have hb : ∀ᶠ b : B in 𝓝 p.2, b = p.2 := by
    rw [nhds_discrete]
    exact rfl
  apply (continuousAt_const (y := p.1 • p.2)).congr_of_eventuallyEq
  filter_upwards [(continuous_snd.tendsto p).eventually hb, (continuous_fst.tendsto p).eventually (nearby p.1 (p.2:L))] with q hq he
  exact (congrArg (q.1 • ·) hq).trans (Subtype.ext ((action _ _).trans (he.trans (action _ _).symm)))

open IsLocalRing
abbrev P := maximalIdeal R
abbrev residueEquiv : (R ⧸ P) ≃+* ZMod 5 := PadicInt.residueField

theorem residue_card : Nat.card (R ⧸ P) = 5 :=
  (Nat.card_congr residueEquiv.toEquiv).trans ((Nat.card_eq_fintype_card).trans (ZMod.card _))

local instance : CharP (R ⧸ P) 5 :=
  CharP.of_ringHom_of_ne_zero residueEquiv.symm.toRingHom 5 (by decide)

theorem residue_fixed (x : R ⧸ P) : x ^ 5 = x :=
  residueEquiv.injective ((map_pow residueEquiv x 5).trans (ZMod.pow_card _))

theorem fifth (x : B) : ∃ y : B, y ^ 5 = x :=
  let ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (x:L) (by decide : 0 < 5)
  have hi : IsIntegral R z := IsIntegral.of_pow (by decide : 0 < 5)
    (hz.symm ▸ (show IsIntegral R (x:L) from x.property))
  ⟨⟨z,hi⟩,Subtype.ext hz⟩

theorem fifth_surj (Q : Ideal B) : Function.Surjective (fun x : B ⧸ Q => x ^ 5) :=
  fun x =>
    let ⟨y,hy⟩ := Ideal.Quotient.mk_surjective x
    let ⟨z,hz⟩ := fifth y
    ⟨Ideal.Quotient.mk Q z, (map_pow (Ideal.Quotient.mk Q) z 5).symm.trans
      ((congrArg (Ideal.Quotient.mk Q) hz).trans hy)⟩

section
variable (Q : Ideal B) [Q.IsMaximal] [Q.LiesOver P]
attribute [local instance] Ideal.Quotient.field
local instance : CharP (B ⧸ Q) 5 :=
  CharP.of_ringHom_of_ne_zero (algebraMap (R ⧸ P) (B ⧸ Q)) 5 (by decide)

def residueFr : (B ⧸ Q) ≃ₐ[R ⧸ P] B ⧸ Q where
  __ := RingEquiv.ofBijective (frobenius (B ⧸ Q) 5)
    ⟨(frobenius (B ⧸ Q) 5).injective, fifth_surj Q⟩
  commutes' x := (map_pow (algebraMap (R ⧸ P) (B ⧸ Q)) x 5).symm.trans
    (congrArg _ (residue_fixed x))

theorem residue_lift : ∃ σ : Γ, IsArithFrobAt R σ Q :=
  let ⟨g,hg⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := Γ) P Q (residueFr Q)
  have card : Nat.card (R ⧸ Q.under R) = 5 :=
    (congrArg (fun p : Ideal R => Nat.card (R ⧸ p)) (Ideal.LiesOver.over (P := Q) (p := P)).symm).trans residue_card
  ⟨g.1,fun x => Ideal.Quotient.eq.mp
    ((DFunLike.congr_fun hg (Ideal.Quotient.mk Q x)).trans
      ((map_pow (Ideal.Quotient.mk Q) x 5).symm.trans
        (congrArg (fun n : ℕ => Ideal.Quotient.mk Q (x ^ n)) card.symm)))⟩

omit [Q.IsMaximal] in
theorem nonzero_mod {m : ℕ} (hm : ¬5 ∣ m) : (m:B) ∉ Q :=
  fun h =>
    have under : (m:R) ∈ Q.under R := show algebraMap R B (m:R) ∈ Q from
      (map_natCast (algebraMap R B) m).symm ▸ h
    have down : (m:R) ∈ P := (Ideal.LiesOver.over (P := Q) (p := P)).symm ▸ under
    have e : Ideal.Quotient.mk P (m:R) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr down
    let f := residueEquiv.toRingHom.comp (Ideal.Quotient.mk P)
    hm ((ZMod.natCast_eq_zero_iff m 5).mp ((map_natCast f m).symm.trans
      ((congrArg residueEquiv e).trans (map_zero _))))

end

def IsFrob (σ : Γ) : Prop :=
  ∀ (m : ℕ), ¬ 5 ∣ m → ∀ ζ : L, ζ ^ m = 1 → σ ζ = ζ ^ 5

theorem ab_inj : Function.Injective (algebraMap R B) :=
  fun a b e => IsFractionRing.injective R F ((algebraMap F L).injective
    ((IsScalarTower.algebraMap_apply R F L a).symm.trans
      ((congrArg (fun x : B => (x:L)) e).trans (IsScalarTower.algebraMap_apply R F L b))))

theorem exists_frob : ∃ σ : Γ, IsFrob σ :=
  let ⟨Q,hQ,he⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := B) P
    (le_trans ((RingHom.injective_iff_ker_eq_bot _).mp ab_inj).le bot_le)
  letI : Q.IsMaximal := hQ
  letI : Q.LiesOver P := ⟨he.symm⟩
  let ⟨σ,hσ⟩ := residue_lift Q
  ⟨σ, fun m hm ζ hζ =>
    have hp : 0 < m := Nat.pos_of_ne_zero fun e => hm (e ▸ dvd_zero 5)
    let b : B := ⟨ζ, IsIntegral.of_pow hp (hζ.symm ▸ isIntegral_one)⟩
    have hb : b ^ m = 1 := Subtype.ext hζ
    have h := AlgHom.IsArithFrobAt.apply_of_pow_eq_one hσ hb (nonzero_mod Q hm)
    have card : Nat.card (R ⧸ Q.under R) = 5 :=
      (congrArg (fun p : Ideal R => Nat.card (R ⧸ p)) he).trans residue_card
    (action σ b).symm.trans ((congrArg (fun x : B => (x:L)) h).trans
        (congrArg (fun n : ℕ => ζ ^ n) card))⟩
end BKN.Five.Local
#print axioms BKN.Five.Local.nearby
#print axioms BKN.Five.Local.exists_frob
