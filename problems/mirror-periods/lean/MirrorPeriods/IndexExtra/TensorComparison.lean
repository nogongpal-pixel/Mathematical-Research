module

public import MirrorPeriods.IndexExtra.TensorDual
public import MirrorPeriods.IndexExtra.FunctionalGluing

/-!
# Identifying the two sheaf duals by a free cover and Hartogs extension
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {n k : ℕ} {S T U : Set (QuotientPoints n)} {ι : Type*}

theorem BigCover.tensor_ext (C : BigCover S ι) (hn : 2 ≤ n) {D E : TensorDual S k}
    (h : ∀ i, D.restrict (C.sub i) = E.restrict (C.sub i)) : D = E := by
  apply TensorDual.ext
  intro T hT ht f
  apply scalar_inter_ext C hn hT ht
  intro i
  rw [D.natural _ _ _ (hT.inter (C.isOpen i)), E.natural _ _ _ (hT.inter (C.isOpen i))]
  exact congrArg (fun A : TensorDual (C.piece i) k =>
    A.app _ (hT.inter (C.isOpen i)) Set.inter_subset_right
      (fun j => restrictPower Set.inter_subset_left 1 (f j))) (h i)

theorem tensor_injective (hn : 2 ≤ n) (hS : QuotientOpen S) :
    Function.Injective (PowerDual.toTensor (S := S) (k := k) hn) := by
  intro d e he
  obtain ⟨C,hC⟩ := framed_cover hn hS 1
  apply C.dual_ext hn
  intro i
  obtain ⟨G,hG,h⟩ := hC i
  apply tensor_inj_of_frame hn hG h
  exact congrArg (fun E : TensorDual S k => E.restrict (C.sub i)) he

theorem tensor_surjective (hn : 2 ≤ n) (hS : QuotientOpen S) :
    Function.Surjective (PowerDual.toTensor (S := S) (k := k) hn) := by
  intro D
  obtain ⟨C,hC⟩ := framed_cover hn hS 1
  have h (i) : ∃ d : PowerDual (C.piece i) k,
      d.toTensor hn = D.restrict (C.sub i) := by
    obtain ⟨G,hG,h⟩ := hC i
    exact tensor_surj_of_frame hn (C.isOpen i) hG h _
  obtain ⟨d,hd⟩ := Classical.axiomOfChoice h
  have compat : C.DualCompatible d := by
    intro i j
    apply tensor_injective hn ((C.isOpen i).inter (C.isOpen j))
    rw [tensor_restrict,tensor_restrict,hd i,hd j]
    rfl
  obtain ⟨e,he,_⟩ := C.dual_glue d hn compat
  refine ⟨e,C.tensor_ext hn ?_⟩
  intro i
  rw [← tensor_restrict,he i,hd i]

noncomputable def dualEquiv (hn : 2 ≤ n) (hS : QuotientOpen S) (k : ℕ) :
    PowerDual S k ≃ TensorDual S k :=
  Equiv.ofBijective (PowerDual.toTensor hn) ⟨tensor_injective hn hS,tensor_surjective hn hS⟩

noncomputable def TensorDual.untensor (hn : 2 ≤ n) (hS : QuotientOpen S) (D : TensorDual S k) :
    PowerDual S k := (dualEquiv hn hS k).symm D

theorem tensor_inverse (hn : 2 ≤ n) (hS : QuotientOpen S) (D : TensorDual S k) :
    (D.untensor hn hS).toTensor hn = D := (dualEquiv hn hS k).apply_symm_apply D

theorem tensor_left_inverse (hn : 2 ≤ n) (hS : QuotientOpen S) (d : PowerDual S k) :
    (d.toTensor hn).untensor hn hS = d := (dualEquiv hn hS k).symm_apply_apply d

theorem untensor_add (hn : 2 ≤ n) (hS : QuotientOpen S) (D E : TensorDual S k) :
    (D.add E).untensor hn hS = (D.untensor hn hS).add (E.untensor hn hS) := by
  apply tensor_injective hn hS
  rw [tensor_add,tensor_inverse,tensor_inverse,tensor_inverse]

theorem untensor_scale (hn : 2 ≤ n) (hS : QuotientOpen S) (a : scalarRing S) (D : TensorDual S k) :
    (D.scale a).untensor hn hS = (D.untensor hn hS).scale a := by
  apply tensor_injective hn hS
  rw [tensor_scale,tensor_inverse,tensor_inverse]

theorem untensor_restrict (hn : 2 ≤ n) (hS : QuotientOpen S) (hT : QuotientOpen T)
    (ht : T ⊆ S) (D : TensorDual S k) :
    (D.restrict ht).untensor hn hT = (D.untensor hn hS).restrict ht := by
  apply tensor_injective hn hT
  rw [tensor_restrict,tensor_inverse,tensor_inverse]

end MirrorPeriods.Index
