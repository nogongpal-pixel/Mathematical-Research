module

public import MirrorPeriods.IndexExtra.SectionCover

/-!
# Gluing sections across a cover of the free locus
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {n k : ℕ} {S : Set (QuotientPoints n)} {ι : Type*}

namespace BigCover

variable (C : BigCover S ι)

def ScalarCompatible (a : ∀ i, scalarRing (C.piece i)) : Prop :=
  ∀ i j, restrictScalar (Set.inter_subset_left (s := C.piece i) (t := C.piece j)) (a i) =
    restrictScalar Set.inter_subset_right (a j)

def PowerCompatible (f : ∀ i, powerModule (C.piece i) k) : Prop :=
  ∀ i j, restrictPower (Set.inter_subset_left (s := C.piece i) (t := C.piece j)) k (f i) =
    restrictPower Set.inter_subset_right k (f j)

end BigCover

variable (C : BigCover S ι)

theorem scalar_values (a : ∀ i, scalarRing (C.piece i)) (h : C.ScalarCompatible a) :
    ∃ b : OpenPoint n → ℂ,
      ∀ q i (hq : q.val ∈ C.piece i), b q = sValue (a i) q hq := by
  apply Classical.axiomOfChoice (r := fun q c =>
    ∀ i (hq : q.val ∈ C.piece i), c = sValue (a i) q hq)
  intro q
  by_cases hs : q.val ∈ S
  · obtain ⟨i,hi⟩ := C.covers q hs
    refine ⟨sValue (a i) q hi,?_⟩
    intro j hj
    exact congrArg (fun z => sValue (S := C.piece i ∩ C.piece j) z q ⟨hi,hj⟩) (h i j)
  exact ⟨0,fun i hi => (hs (C.sub i hi)).elim⟩

theorem power_values (f : ∀ i, powerModule (C.piece i) k) (h : C.PowerCompatible f) :
    ∃ b : QuotientValues n k,
      ∀ q i (hq : q.val ∈ C.piece i), b q = pValue (f i) q hq := by
  apply Classical.axiomOfChoice (β := fun q : OpenPoint n => Blocks q.rep k → ℂ) (r := fun q c =>
    ∀ i (hq : q.val ∈ C.piece i), c = pValue (f i) q hq)
  intro q
  by_cases hs : q.val ∈ S
  · obtain ⟨i,hi⟩ := C.covers q hs
    refine ⟨pValue (f i) q hi,?_⟩
    intro j hj
    exact congrArg (fun z => pValue (S := C.piece i ∩ C.piece j) z q ⟨hi,hj⟩) (h i j)
  exact ⟨0,fun i hi => (hs (C.sub i hi)).elim⟩

theorem BigCover.scalar_glue (hn : 2 ≤ n) (hS : QuotientOpen S)
    (a : ∀ i, scalarRing (C.piece i)) (h : C.ScalarCompatible a) :
    ∃! b : scalarRing S, ∀ i, restrictScalar (C.sub i) b = a i := by
  obtain ⟨b,hb⟩ := scalar_values C a h
  have hr : RestrictedScalar S b := by
    apply C.scalar_restricted
    intro i
    obtain ⟨g,hg,he⟩ := scalar_rep (a i)
    refine ⟨_,RegOn.mono hg Set.inter_subset_right,?_⟩
    intro x hx hq
    exact (he ⟨_,hq⟩).symm.trans (hb (openPoint x hx) i hq).symm
  obtain ⟨f,hf,he⟩ := hr.extend hn hS
  have hs (i) : restrictScalar (C.sub i) hf.section = a i := by
    apply MirrorPeriods.Index.scalar_ext hn (C.isOpen i)
    intro q hq
    exact (he q (C.sub i hq)).trans (hb q i hq)
  exact ⟨_,hs,fun _ h' => C.scalar_ext hn hS fun i => (h' i).trans (hs i).symm⟩

theorem BigCover.power_glue (a : ∀ i, powerModule (C.piece i) k)
    (h : C.PowerCompatible a) :
    ∃! b : powerModule S k, ∀ i, restrictPower (C.sub i) k b = a i := by
  obtain ⟨F,hF⟩ := power_values C a h
  have hr : PowerRegular S F := by
    apply C.power_regular
    intro i
    obtain ⟨G,hG,he⟩ := power_rep (a i)
    exact hG.congr fun q hq => (he ⟨q,hq⟩).symm.trans (hF q i hq).symm
  have hs (i) : restrictPower (C.sub i) k hr.section = a i :=
    MirrorPeriods.Index.power_ext (fun q hq => hF q i hq)
  exact ⟨_,hs,fun _ h' => C.power_ext fun i => (h' i).trans (hs i).symm⟩

end MirrorPeriods.Index
