/-
Model ID: GPT-6 (exact ID unavailable)
The algebra of normal coordinates is the integral closure of the
projected coordinate ring in its own field of fractions.
-/
import Charts
noncomputable section
namespace BKN.Five
attribute [local instance] regularDomain regularClosed

private lemma fraction_of_away {B K : Type} [CommRing B] [IsDomain B] [Algebra F B]
    [Field K] [Algebra B K] [IsFractionRing B K]
    (A : Subalgebra F B) (t : A) [IsLocalization.Away t B] :
    IsFractionRing A K := by
  have h : Function.Injective (algebraMap A K) := fun _ _ hab =>
    Subtype.ext (IsFractionRing.injective B K hab)
  haveI : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective _ _).mpr h
  have ht : algebraMap A K t ≠ 0 :=
    (IsLocalization.Away.algebraMap_isUnit (S := B) t).map (algebraMap B K) |>.ne_zero
  apply IsFractionRing.of_field
  intro x
  obtain ⟨a,b,_,e⟩ := IsFractionRing.div_surjective (A := B) x
  obtain ⟨m,c,hc⟩ := IsLocalization.Away.surj t a
  obtain ⟨n,d,hd⟩ := IsLocalization.Away.surj t b
  refine ⟨c * t^n,d * t^m,?_⟩
  have ec := congrArg (algebraMap B K) hc
  have ed := congrArg (algebraMap B K) hd
  rw [map_mul,map_pow] at ec ed
  change algebraMap B K a * algebraMap A K t ^ m = algebraMap A K c at ec
  change algebraMap B K b * algebraMap A K t ^ n = algebraMap A K d at ed
  rw [map_mul,map_mul,map_pow,map_pow,←ec,←ed,mul_assoc,mul_assoc,mul_comm (algebraMap A K t ^ n)]
  exact e.symm.trans (mul_div_mul_right _ _ (mul_ne_zero (pow_ne_zero m ht) (pow_ne_zero n ht))).symm

private lemma full_closure {B K : Type} [CommRing B] [IsDomain B] [Algebra F B]
    [Field K] [Algebra B K] [IsFractionRing B K] [IsIntegrallyClosed B]
    (A D : Subalgebra F B) (hD : ∀ b : B, b ∈ D ↔ IsIntegral A b) :
    IsIntegralClosure D A K := by
  refine ⟨fun _ _ h => Subtype.ext (IsFractionRing.injective B K h),fun {x} => ?_⟩
  have e (b : B) : IsIntegral A (algebraMap B K b) ↔ IsIntegral A b :=
    isIntegral_algebraMap_iff (IsFractionRing.injective B K)
  constructor
  · intro h
    obtain ⟨b,hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (show IsIntegral B x from h.tower_top)
    exact ⟨⟨b,(hD b).mpr ((e b).mp (hb.symm ▸ h))⟩,hb⟩
  · rintro ⟨b,rfl⟩
    exact (e b.val).mpr ((hD b.val).mp b.property)

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

/-- Both the group chart and the affine image have the same function field. -/
theorem projectedFraction :
    IsFractionRing projectedRing (FractionRing regularRing) := by
  haveI := projectedLocalization
  exact fraction_of_away projectedRing projectedZ

theorem normalFraction :
    IsFractionRing normalRing (FractionRing regularRing) := by
  haveI := normalLocalization
  exact fraction_of_away normalRing normalZ

/-- Integral closure in the full field of fractions of the affine image algebra. -/
theorem normalization :
    IsIntegralClosure normalRing projectedRing (FractionRing regularRing) :=
  full_closure projectedRing normalRing (fun _ => Iff.rfl)

end BKN.Five
#print axioms BKN.Five.projectedFraction
#print axioms BKN.Five.normalFraction
#print axioms BKN.Five.normalization

