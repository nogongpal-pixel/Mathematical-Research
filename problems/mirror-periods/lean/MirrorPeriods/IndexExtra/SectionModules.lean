module

public import MirrorPeriods.IndexExtra.PowerSections
public import Mathlib.Algebra.Module.RingHom

/-!
# Modules of actual sections and their restriction maps
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {n k : ℕ} {S T : Set (QuotientPoints n)}

/-- The structure algebra of a quotient open. -/
noncomputable def scalarRing (S : Set (QuotientPoints n)) : Subalgebra ℂ (S → ℂ) where
  carrier := {a | ∃ b : QuotientPoints n → ℂ, ScalarRegular S b ∧ ∀ q : S, a q = b q.val}
  zero_mem' := ⟨_,scalar_constant _ 0,fun _ => rfl⟩
  one_mem' := ⟨_,scalar_constant _ 1,fun _ => rfl⟩
  algebraMap_mem' c := ⟨_,scalar_constant _ c,fun _ => rfl⟩
  add_mem' := by
    rintro a b ⟨f,hf,he⟩ ⟨g,hg,hh⟩
    exact ⟨_,hf.add hg,fun q => congrArg₂ (·+·) (he q) (hh q)⟩
  mul_mem' := by
    rintro a b ⟨f,hf,he⟩ ⟨g,hg,hh⟩
    exact ⟨_,hf.mul hg,fun q => congrArg₂ (·*·) (he q) (hh q)⟩

theorem scalar_rep (a : scalarRing S) :
    ∃ b : QuotientPoints n → ℂ, ScalarRegular S b ∧ ∀ q : S, a.val q = b q.val := a.property

noncomputable def ScalarRegular.section {a : QuotientPoints n → ℂ}
    (ha : ScalarRegular S a) : scalarRing S :=
  ⟨fun q => a q.val,a,ha,fun _ => rfl⟩

noncomputable def restrictScalar (h : T ⊆ S) : scalarRing S →+* scalarRing T where
  toFun a := ⟨fun q => a.val (Set.inclusion h q),by
    obtain ⟨b,hb,he⟩ := scalar_rep a
    exact ⟨b,hb.mono h,fun q => he (Set.inclusion h q)⟩
  ⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

abbrev OpenPart (S : Set (QuotientPoints n)) :=
  {q : OpenPoint n // q.val ∈ S}

def baseOf (q : OpenPart S) : S := ⟨q.val.val,q.property⟩

abbrev ValuesOn (S : Set (QuotientPoints n)) (k : ℕ) :=
  ∀ q : OpenPart S, Blocks q.val.rep k → ℂ

noncomputable def scalarAction (S : Set (QuotientPoints n)) (k : ℕ) :
    scalarRing S →+* ValuesOn S k where
  toFun a q _ := a.val (baseOf q)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

noncomputable scoped instance valuesModule (S : Set (QuotientPoints n)) (k : ℕ) :
    Module (scalarRing S) (ValuesOn S k) := Module.compHom _ (scalarAction S k)

theorem scalarAction_apply (a : scalarRing S) (F : ValuesOn S k)
    (q : OpenPart S) (v : Blocks q.val.rep k) :
    (a • F) q v = a.val (baseOf q) * F q v := rfl

/-- The sections of the direct image of the k-th canonical power,
as a module over the ring of regular functions on the whole open. -/
noncomputable def powerModule (S : Set (QuotientPoints n)) (k : ℕ) :
    Submodule (scalarRing S) (ValuesOn S k) where
  carrier := {f | ∃ F : QuotientValues n k, PowerRegular S F ∧
    ∀ q : OpenPart S, f q = F q.val}
  zero_mem' := ⟨_,power_zero S k,fun _ => rfl⟩
  add_mem' := by
    rintro f g ⟨F,hF,he⟩ ⟨G,hG,hh⟩
    exact ⟨_,hF.add hG,fun q => congrArg₂ (·+·) (he q) (hh q)⟩
  smul_mem' := by
    rintro a f ⟨F,hF,he⟩
    obtain ⟨b,hb,hb'⟩ := scalar_rep a
    refine ⟨_,hF.multiply hb,?_⟩
    intro q
    funext v
    rw [scalarAction_apply,hb',he]; rfl

theorem power_rep (f : powerModule S k) : ∃ F : QuotientValues n k,
    PowerRegular S F ∧ ∀ q : OpenPart S, f.val q = F q.val := f.property

noncomputable def PowerRegular.section {F : QuotientValues n k}
    (hF : PowerRegular S F) : powerModule S k :=
  ⟨fun q => F q.val,F,hF,fun _ => rfl⟩

def includePart (h : T ⊆ S) (q : OpenPart T) : OpenPart S :=
  ⟨q.val,h q.property⟩

noncomputable def restrictPower (h : T ⊆ S) (k : ℕ) :
    powerModule S k →ₛₗ[restrictScalar h] powerModule T k where
  toFun f := ⟨fun q => f.val (includePart h q),by
    obtain ⟨F,hF,he⟩ := power_rep f
    exact ⟨F,hF.mono h,fun q => he (includePart h q)⟩
  ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_scalar_id (a : scalarRing S) :
    restrictScalar (Set.Subset.rfl : S ⊆ S) a = a := rfl

theorem restrict_power_id (F : powerModule S k) :
    restrictPower (Set.Subset.rfl : S ⊆ S) k F = F := rfl

theorem restrict_scalar_comp {R : Set (QuotientPoints n)}
    (h : T ⊆ S) (h' : R ⊆ T) (a : scalarRing S) :
    restrictScalar h' (restrictScalar h a) = restrictScalar (h'.trans h) a := rfl

theorem restrict_power_comp {R : Set (QuotientPoints n)}
    (h : T ⊆ S) (h' : R ⊆ T) (F : powerModule S k) :
    restrictPower h' k (restrictPower h k F) = restrictPower (h'.trans h) k F := rfl

end MirrorPeriods.Index
