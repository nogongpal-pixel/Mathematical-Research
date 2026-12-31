module

public import MirrorPeriods.IndexExtra.TensorReflexive

/-!
# The order of the canonical sheaf in reflexive tensor powers
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {n k : ℕ} {S T U : Set (QuotientPoints n)}

/-- A natural linear isomorphism from the structure sheaf to the sheaf
double dual of the k-fold tensor of the canonical sheaf. Linearity is
written after evaluation against arbitrary sections of the dual. -/
structure ReflexiveIso (S : Set (QuotientPoints n)) (k : ℕ) where
  iso : ∀ T : Set (QuotientPoints n), QuotientOpen T → T ⊆ S →
    scalarRing T ≃ TensorBidual T k
  add : ∀ T U hT hU ht (hu : U ⊆ T) a b D,
    (iso T hT ht (a + b)).app U hU hu D =
      (iso T hT ht a).app U hU hu D + (iso T hT ht b).app U hU hu D
  scale : ∀ T U hT hU ht (hu : U ⊆ T) a b D,
    (iso T hT ht (a * b)).app U hU hu D =
      restrictScalar hu a * (iso T hT ht b).app U hU hu D
  natural : ∀ T U hT hU ht (hu : U ⊆ T) a,
    (iso T hT ht a).restrict hu = iso U hU (hu.trans ht) (restrictScalar hu a)

noncomputable def PowerIso.toReflexive (hn : 2 ≤ n) (e : PowerIso S k) :
    ReflexiveIso S k where
  iso T hT ht := (e.iso T hT ht).toEquiv.trans (reflexivePower hn hT k)
  add := by
    intro T U hT hU ht hu a b D
    simp only [Equiv.trans_apply,LinearEquiv.coe_toEquiv,map_add]
    exact reflexivePower_add hn hT _ _ hU hu D
  scale := by
    intro T U hT hU ht hu a b D
    simp only [Equiv.trans_apply,LinearEquiv.coe_toEquiv]
    rw [← smul_eq_mul,(e.iso T hT ht).map_smul]
    exact reflexivePower_mul hn hT _ _ hU hu D
  natural := by
    intro T U hT hU ht hu a
    simp only [Equiv.trans_apply,LinearEquiv.coe_toEquiv]
    rw [reflexivePower_natural hn hT hU,e.natural _ _ _ hU]

noncomputable def ReflexiveIso.linear (hn : 2 ≤ n) (e : ReflexiveIso S k)
    (hT : QuotientOpen T) (ht : T ⊆ S) :
    scalarRing T ≃ₗ[scalarRing T] powerModule T k where
  toFun := (e.iso T hT ht).trans (reflexivePower hn hT k).symm
  invFun := ((e.iso T hT ht).trans (reflexivePower hn hT k).symm).symm
  left_inv := ((e.iso T hT ht).trans (reflexivePower hn hT k).symm).left_inv
  right_inv := ((e.iso T hT ht).trans (reflexivePower hn hT k).symm).right_inv
  map_add' := by
    intro a b
    apply (reflexivePower hn hT k).injective
    apply TensorBidual.ext
    intro U hU hu D
    rw [reflexivePower_add]
    simpa only [Equiv.trans_apply,Equiv.apply_symm_apply] using e.add T U hT hU ht hu a b D
  map_smul' := by
    intro a b
    apply (reflexivePower hn hT k).injective
    apply TensorBidual.ext
    intro U hU hu D
    erw [reflexivePower_mul hn hT a]
    simpa only [Equiv.trans_apply,Equiv.apply_symm_apply,smul_eq_mul] using e.scale T U hT hU ht hu a b D

theorem ReflexiveIso.linear_apply (hn : 2 ≤ n) (e : ReflexiveIso S k)
    (hT : QuotientOpen T) (ht : T ⊆ S) (a : scalarRing T) :
    reflexivePower hn hT k (e.linear hn hT ht a) = e.iso T hT ht a :=
  (reflexivePower hn hT k).apply_symm_apply _

noncomputable def ReflexiveIso.toPower (hn : 2 ≤ n) (e : ReflexiveIso S k) :
    PowerIso S k where
  iso _ hT ht := e.linear hn hT ht
  natural := by
    intro T U hT hU ht hu a
    apply (reflexivePower hn hU k).injective
    rw [← reflexivePower_natural hn hT hU,e.linear_apply,e.linear_apply,e.natural _ _ _ hU]

def ReflexiveTrivial (n k : ℕ) : Prop :=
  Nonempty (ReflexiveIso (Set.univ : Set (QuotientPoints n)) k)

theorem reflexive_trivial (hn : 2 ≤ n) (k : ℕ) :
    ReflexiveTrivial n k ↔ ExtendedTrivial n k :=
  ⟨Nonempty.map (ReflexiveIso.toPower hn),Nonempty.map (PowerIso.toReflexive hn)⟩

theorem reflexive_trivial_iff (hn : 2 ≤ n) (k : ℕ) :
    ReflexiveTrivial n k ↔ quotientIndex n ∣ k :=
  (reflexive_trivial hn k).trans (extended_trivial_iff hn k)

theorem reflexive_least (hn : 2 ≤ n) :
    IsLeast {k : ℕ | 0 < k ∧ ReflexiveTrivial n k} (quotientIndex n) := by
  simp only [reflexive_trivial hn]
  exact quotient_index_least hn

/-- Order of the canonical sheaf under reflexive tensor products. -/
noncomputable def reflexiveIndex (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ ReflexiveTrivial n k}

theorem reflexive_index_eq (hn : 2 ≤ n) : reflexiveIndex n = quotientIndex n :=
  (reflexive_least hn).csInf_eq

theorem reflexive_index (hn : 2 ≤ n) : (reflexiveIndex n : ℤ) = index n := by
  rw [reflexive_index_eq hn,quotient_index hn]

end MirrorPeriods.Index
