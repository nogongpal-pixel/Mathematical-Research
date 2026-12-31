module

public import MirrorPeriods.IndexExtra.Reflexive

/-!
# Gluing linear functionals along the free cover
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {n k : ℕ} {S T U : Set (QuotientPoints n)} {ι : Type*}

variable (C : BigCover S ι) (d : ∀ i, PowerDual (C.piece i) k)

def BigCover.DualCompatible : Prop :=
  ∀ i j, (d i).restrict (Set.inter_subset_left (s := C.piece i) (t := C.piece j)) =
    (d j).restrict Set.inter_subset_right

noncomputable def localFunctional (hT : QuotientOpen T) (i : ι) (f : powerModule T k) :
    scalarRing (T ∩ C.piece i) :=
  (d i).app _ (hT.inter (C.isOpen i)) Set.inter_subset_right
    (restrictPower Set.inter_subset_left k f)

theorem localFunctional_compatible (hd : C.DualCompatible d)
    (hT : QuotientOpen T) (ht : T ⊆ S) (f : powerModule T k) :
    (C.inter T hT ht).ScalarCompatible (fun i => localFunctional C d hT i f) := by
  intro i j
  let V := (T ∩ C.piece i) ∩ (T ∩ C.piece j)
  have hV : QuotientOpen V := (hT.inter (C.isOpen i)).inter (hT.inter (C.isOpen j))
  have h : V ⊆ C.piece i ∩ C.piece j := fun _ h => ⟨h.1.2,h.2.2⟩
  have hv : V ⊆ T := fun _ h => h.1.1
  change restrictScalar (Set.inter_subset_left : V ⊆ T ∩ C.piece i)
      (localFunctional C d hT i f) =
    restrictScalar (Set.inter_subset_right : V ⊆ T ∩ C.piece j) (localFunctional C d hT j f)
  unfold localFunctional
  rw [(d i).natural _ _ _ hV,(d j).natural _ _ _ hV]
  exact congrArg (fun D : PowerDual (C.piece i ∩ C.piece j) k =>
    D.app V hV h (restrictPower hv k f)) (hd i j)

theorem localFunctional_natural (hT : QuotientOpen T) (hU : QuotientOpen U)
    (hUT : U ⊆ T) (i : ι) (f : powerModule T k) :
    restrictScalar (Set.inter_subset_inter hUT Set.Subset.rfl) (localFunctional C d hT i f) =
      localFunctional C d hU i (restrictPower hUT k f) :=
  (d i).natural _ _ (hT.inter (C.isOpen i)) (hU.inter (C.isOpen i))
    Set.inter_subset_right (Set.inter_subset_inter hUT Set.Subset.rfl) _

variable (hn : 2 ≤ n) (hd : C.DualCompatible d)

noncomputable def gluedValue (hT : QuotientOpen T) (ht : T ⊆ S) (f : powerModule T k) :
    scalarRing T :=
  Classical.choose (((C.inter T hT ht).scalar_glue hn hT _
    (localFunctional_compatible C d hd hT ht f)).exists)

theorem gluedValue_eq (hT : QuotientOpen T) (ht : T ⊆ S) (f : powerModule T k) (i : ι) :
    restrictScalar (Set.inter_subset_left (t := C.piece i)) (gluedValue C d hn hd hT ht f) =
      localFunctional C d hT i f :=
  Classical.choose_spec (((C.inter T hT ht).scalar_glue hn hT _
    (localFunctional_compatible C d hd hT ht f)).exists) i

theorem gluedValue_natural (hT : QuotientOpen T) (hU : QuotientOpen U)
    (ht : T ⊆ S) (hu : U ⊆ T) (f : powerModule T k) :
    restrictScalar hu (gluedValue C d hn hd hT ht f) =
      gluedValue C d hn hd hU (hu.trans ht) (restrictPower hu k f) := by
  apply (C.inter U hU (hu.trans ht)).scalar_ext hn hU
  intro i
  let h : U ∩ C.piece i ⊆ T ∩ C.piece i := Set.inter_subset_inter hu Set.Subset.rfl
  exact (congrArg (restrictScalar h) (gluedValue_eq C d hn hd hT ht f i)).trans
    ((localFunctional_natural C d hT hU hu i f).trans
      (gluedValue_eq C d hn hd hU (hu.trans ht) _ i).symm)

theorem scalar_inter_ext (hn : 2 ≤ n) (hT : QuotientOpen T) (ht : T ⊆ S)
    {a b : scalarRing T}
    (h : ∀ i, restrictScalar (Set.inter_subset_left (t := C.piece i)) a =
      restrictScalar Set.inter_subset_left b) : a = b :=
  (C.inter T hT ht).scalar_ext hn hT h

noncomputable def gluedLinear (hT : QuotientOpen T) (ht : T ⊆ S) :
    powerModule T k →ₗ[scalarRing T] scalarRing T where
  toFun := gluedValue C d hn hd hT ht
  map_add' := by
    intro f g
    apply scalar_inter_ext C hn hT ht
    intro i
    rw [map_add,gluedValue_eq,gluedValue_eq,gluedValue_eq]
    simp only [localFunctional,map_add]
  map_smul' := by
    intro c f
    apply scalar_inter_ext C hn hT ht
    intro i
    rw [smul_eq_mul,map_mul,gluedValue_eq,gluedValue_eq]
    simp only [localFunctional,map_smulₛₗ,smul_eq_mul,RingHom.id_apply]

noncomputable def glueFunctional : PowerDual S k where
  app _ hT ht := gluedLinear C d hn hd hT ht
  natural _ _ hT hU ht hu := gluedValue_natural C d hn hd hT hU ht hu

theorem glueFunctional_restrict (i : ι) :
    (glueFunctional C d hn hd).restrict (C.sub i) = d i := by
  apply PowerDual.ext
  intro T hT ht f
  let h : T ⊆ T ∩ C.piece i := fun _ hx => ⟨hx,ht hx⟩
  have hg := gluedValue_eq C d hn hd hT (ht.trans (C.sub i)) f i
  have hh := (d i).natural _ _ (hT.inter (C.isOpen i)) hT Set.inter_subset_right h
    (restrictPower Set.inter_subset_left k f)
  exact (congrArg (restrictScalar h) hg).trans hh

theorem BigCover.dual_ext (hn : 2 ≤ n) {b e : PowerDual S k}
    (h : ∀ i, b.restrict (C.sub i) = e.restrict (C.sub i)) : b = e := by
  apply PowerDual.ext
  intro T hT ht f
  apply scalar_inter_ext C hn hT ht
  intro i
  rw [b.natural _ _ _ (hT.inter (C.isOpen i)),e.natural _ _ _ (hT.inter (C.isOpen i))]
  exact congrArg (fun D : PowerDual (C.piece i) k =>
    D.app _ (hT.inter (C.isOpen i)) Set.inter_subset_right (restrictPower Set.inter_subset_left k f))
      (h i)

theorem BigCover.dual_glue (hn : 2 ≤ n) (hd : C.DualCompatible d) :
    ∃! b : PowerDual S k, ∀ i, b.restrict (C.sub i) = d i :=
  ⟨_,glueFunctional_restrict C d hn hd,fun _ he => C.dual_ext hn fun i =>
    (he i).trans (glueFunctional_restrict C d hn hd i).symm⟩

end MirrorPeriods.Index
