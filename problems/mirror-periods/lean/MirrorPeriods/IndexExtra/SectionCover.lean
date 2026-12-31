module

public import MirrorPeriods.IndexExtra.LocalGenerator

/-!
# Covers of the big open and uniqueness of sections
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {n k : ℕ} {S T : Set (QuotientPoints n)} {ι : Type*}

/-- A family of quotient opens covering at least the part of S in the
free locus. Such covers allow the omitted strata to be handled explicitly. -/
structure BigCover (S : Set (QuotientPoints n)) (ι : Type*) where
  piece : ι → Set (QuotientPoints n)
  isOpen : ∀ i, QuotientOpen (piece i)
  sub : ∀ i, piece i ⊆ S
  covers : ∀ q : OpenPoint n, q.val ∈ S → ∃ i, q.val ∈ piece i

noncomputable def sValue (a : scalarRing S) (q : OpenPoint n) (hq : q.val ∈ S) : ℂ :=
  a.val ⟨q.val,hq⟩

noncomputable def pValue (f : powerModule S k) (q : OpenPoint n) (hq : q.val ∈ S) :=
  f.val ⟨q,hq⟩

theorem scalar_ext (hn : 2 ≤ n) (hS : QuotientOpen S) {a b : scalarRing S}
    (h : ∀ q : OpenPoint n, ∀ hq : q.val ∈ S, sValue a q hq = sValue b q hq) : a = b := by
  obtain ⟨f,hf,hf'⟩ := scalar_rep a
  obtain ⟨g,hg,hg'⟩ := scalar_rep b
  have he (q : OpenPoint n) (hq : q.val ∈ S) : f q.val = g q.val :=
    (hf' ⟨_,hq⟩).symm.trans ((h q hq).trans (hg' ⟨_,hq⟩))
  apply Subtype.ext
  funext q
  rw [hf',hg',ScalarRegular.unique hn hS hf hg he _ q.property]

theorem power_ext {f g : powerModule S k}
    (h : ∀ q : OpenPoint n, ∀ hq : q.val ∈ S, pValue f q hq = pValue g q hq) : f = g :=
  Subtype.ext (funext fun q => h q.val q.property)

theorem BigCover.scalar_ext (C : BigCover S ι) (hn : 2 ≤ n) (hS : QuotientOpen S)
    {a b : scalarRing S} (h : ∀ i, restrictScalar (C.sub i) a = restrictScalar (C.sub i) b) :
    a = b := by
  apply MirrorPeriods.Index.scalar_ext hn hS
  intro q hq
  obtain ⟨i,hi⟩ := C.covers q hq
  exact congrArg (fun f => sValue f q hi) (h i)

theorem BigCover.power_ext (C : BigCover S ι) {f g : powerModule S k}
    (h : ∀ i, restrictPower (C.sub i) k f = restrictPower (C.sub i) k g) :
    f = g := by
  apply MirrorPeriods.Index.power_ext
  intro q hq
  obtain ⟨i,hi⟩ := C.covers q hq
  exact congrArg (fun F => pValue F q hi) (h i)

theorem BigCover.above_sub (C : BigCover S ι) :
    freeCone n ∩ above S ⊆ ⋃ i, freeCone n ∩ above (C.piece i) := by
  rintro x ⟨hx,hs⟩
  obtain ⟨i,hi⟩ := C.covers (openPoint x hx) hs
  exact Set.mem_iUnion.mpr ⟨i,hx,hi⟩

theorem BigCover.reg (C : BigCover S ι) {a : Cone n → ℂ}
    (h : ∀ i, RegOn (freeCone n ∩ above (C.piece i)) a) :
    RegOn (freeCone n ∩ above S) a :=
  reg_of_local (fun i => coneOpen_free.inter (C.isOpen i)) C.above_sub h

theorem BigCover.power_regular (C : BigCover S ι) {F : QuotientValues n k}
    (h : ∀ i, PowerRegular (C.piece i) F) : PowerRegular S F := by
  classical
  constructor
  · intro q hq
    obtain ⟨i,hi⟩ := C.covers q hq
    exact (h i).alternating q hi
  intro v
  let a : Cone n → ℂ := fun x =>
    if hx : OffPairs x.coord then pullback F x hx (fieldBlocksAt v x) else 0
  have he (x : Cone n) (hx : OffPairs x.coord) :
      a x = pullback F x hx (fieldBlocksAt v x) := by
    simp [a,hx]
  refine ⟨a,C.reg ?_,fun x hx _ => he x hx⟩
  intro i
  obtain ⟨b,hb,hh⟩ := (h i).regular v
  apply hb.congr
  rintro x ⟨hx,hi⟩
  exact (hh x hx hi).trans (he x hx).symm

theorem BigCover.scalar_restricted (C : BigCover S ι) {a : OpenPoint n → ℂ}
    (h : ∀ i, RestrictedScalar (C.piece i) a) : RestrictedScalar S a := by
  classical
  let b : Cone n → ℂ := fun x => if hx : OffPairs x.coord then a (openPoint x hx) else 0
  have he (x : Cone n) (hx : OffPairs x.coord) : b x = a (openPoint x hx) := by
    simp [b,hx]
  refine ⟨b,C.reg ?_,fun x hx _ => he x hx⟩
  intro i
  obtain ⟨c,hc,hh⟩ := h i
  apply hc.congr
  rintro x ⟨hx,hi⟩
  exact (hh x hx hi).trans (he x hx).symm

def BigCover.inter (C : BigCover S ι) (T : Set (QuotientPoints n))
    (hT : QuotientOpen T) (ht : T ⊆ S) : BigCover T ι where
  piece i := T ∩ C.piece i
  isOpen i := hT.inter (C.isOpen i)
  sub _ := Set.inter_subset_left
  covers q hq := by
    obtain ⟨i,hi⟩ := C.covers q (ht hq)
    exact ⟨i,hq,hi⟩

theorem framed_cover (hn : 2 ≤ n) (hS : QuotientOpen S) (k : ℕ) :
    ∃ C : BigCover S (OpenPart S), ∀ i, ∃ G : QuotientValues n k,
      PowerRegular (C.piece i) G ∧ FrameOn (C.piece i) G := by
  obtain ⟨V,hV⟩ := Classical.axiomOfChoice fun q : OpenPart S =>
    generator_in hn k hS q.val q.property
  let C : BigCover S (OpenPart S) :=
    ⟨V,fun q => (hV q).1,fun q => (hV q).2.2.1,fun q hq => ⟨⟨q,hq⟩,(hV _).2.1⟩⟩
  exact ⟨C,fun q => (hV q).2.2.2.2⟩

end MirrorPeriods.Index
