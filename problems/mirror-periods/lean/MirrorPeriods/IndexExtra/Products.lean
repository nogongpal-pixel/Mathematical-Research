module

public import MirrorPeriods.IndexExtra.Reflexive

/-!
# Tensor products of sections of the canonical line
-/

@[expose] public section
namespace MirrorPeriods.Index

open Finset

variable {n k : ℕ} {S T : Set (QuotientPoints n)}

noncomputable def formProduct (F : Fin k → QuotientValues n 1) : QuotientValues n k :=
  fun q v => ∏ i, F i q (fun _ => v i)

theorem formProduct_alternating (hn : 2 ≤ n) (q : OpenPoint n)
    (F : Fin k → QuotientValues n 1) (h : ∀ i, BlockAlternating (F i q)) :
    BlockAlternating (formProduct F q) := by
  obtain ⟨a,ha⟩ := Classical.axiomOfChoice fun i => ((h i).coefficient hn).exists
  have he : formProduct F q = fun v => (∏ i, a i) * volumePower q.rep v := by
    funext v
    simp [formProduct,ha,volumePower,prod_mul_distrib]
  rw [he]; exact block_volume _

theorem formProduct_eval (F : Fin k → QuotientValues n 1) (v : FieldBlocks n k)
    (x : Cone n) (hx : OffPairs x.coord) :
    pullback (formProduct F) x hx (fieldBlocksAt v x) =
      ∏ i, pullback (F i) x hx (fieldBlocksAt (fun _ : Fin 1 => v i) x) := rfl

theorem power_product (hn : 2 ≤ n) (F : Fin k → QuotientValues n 1)
    (h : ∀ i, PowerRegular S (F i)) : PowerRegular S (formProduct F) := by
  refine ⟨fun q hq => formProduct_alternating hn q F (fun i => (h i).alternating q hq),?_⟩
  intro v
  obtain ⟨a,ha⟩ := Classical.axiomOfChoice fun i =>
    (h i).regular (fun _ : Fin 1 => v i)
  refine ⟨_,reg_prod univ (f := a) (fun i => (ha i).1),?_⟩
  intro x hx hy
  rw [formProduct_eval]
  exact prod_congr rfl fun i _ => (ha i).2 _ hx hy

theorem FrameOn.product {F : QuotientValues n 1} (h : FrameOn S F) (k : ℕ) :
    FrameOn S (formProduct (fun _ : Fin k => F)) := by
  intro q hq
  obtain ⟨v,hv⟩ := h q hq
  have he : (fun _ : Fin 1 => v 0) = v :=
    funext fun i => congrArg v (Subsingleton.elim _ _)
  refine ⟨fun _ => v 0,?_⟩
  rw [formProduct]
  exact prod_ne_zero_iff.mpr fun _ _ => show F q (fun _ => v 0) ≠ 0 by rw [he]; exact hv

abbrev FirstFactors (S : Set (QuotientPoints n)) (k : ℕ) := Fin k → powerModule S 1

noncomputable def sectionProduct (hn : 2 ≤ n) (f : FirstFactors S k) : powerModule S k :=
  ⟨fun q v => ∏ i, (f i).val q (fun _ => v i),by
    obtain ⟨F,hF⟩ := Classical.axiomOfChoice fun i => power_rep (f i)
    refine ⟨_,power_product hn F (fun i => (hF i).1),?_⟩
    intro q
    funext v
    exact prod_congr rfl fun i _ => congrFun ((hF i).2 q) _
  ⟩

theorem sectionProduct_restrict (hn : 2 ≤ n) (h : T ⊆ S) (f : FirstFactors S k) :
    restrictPower h k (sectionProduct hn f) =
      sectionProduct hn (fun i => restrictPower h 1 (f i)) := rfl

theorem sectionProduct_update (hn : 2 ≤ n) (f : FirstFactors S k)
    (i : Fin k) (a : powerModule S 1) (q : OpenPart S) (v : Blocks q.val.rep k) :
    (sectionProduct hn (Function.update f i a)).val q v =
      a.val q (fun _ => v i) * ∏ j ∈ univ.erase i, (f j).val q (fun _ => v j) := by
  change (∏ j, (Function.update f i a j).val q (fun _ => v j)) = _
  rw [← mul_prod_erase _ _ (mem_univ i),Function.update_self]
  apply congrArg (_ * ·)
  apply prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1]

noncomputable def tensorProductMap (hn : 2 ≤ n) (S : Set (QuotientPoints n)) (k : ℕ) :
    MultilinearMap (scalarRing S) (fun _ : Fin k => powerModule S 1) (powerModule S k) :=
  MultilinearMap.mk' (sectionProduct hn) (by
    intro f i a b
    apply Subtype.ext
    funext q v
    change (sectionProduct hn _).val q v =
      (sectionProduct hn _).val q v + (sectionProduct hn _).val q v
    rw [sectionProduct_update,sectionProduct_update,sectionProduct_update]
    exact add_mul _ _ _
  ) (by
    intro f i c a
    apply Subtype.ext
    funext q v
    change (sectionProduct hn _).val q v =
      c.val (baseOf q) * (sectionProduct hn (Function.update f i a)).val q v
    rw [sectionProduct_update,sectionProduct_update]
    exact mul_assoc (c.val (baseOf q)) (a.val q (fun _ => v i)) _
  )

end MirrorPeriods.Index
