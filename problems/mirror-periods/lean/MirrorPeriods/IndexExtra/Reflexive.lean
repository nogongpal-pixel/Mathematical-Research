module

public import MirrorPeriods.IndexExtra.Duality

/-!
# Reflexivity across deleted strata by explicit sheaf duality
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {n k : ℕ} {S T U : Set (QuotientPoints n)} {ι : Type*}

theorem iso_cover (hn : 2 ≤ n) (hS : QuotientOpen S) (k : ℕ) :
    ∃ C : BigCover S (OpenPart S), ∀ i, Nonempty (PowerIso (C.piece i) k) := by
  obtain ⟨C,hC⟩ := framed_cover hn hS k
  refine ⟨C,?_⟩
  intro i
  obtain ⟨G,hG,h⟩ := hC i
  exact ⟨frameIso hn hG h⟩

theorem bidual_injective (hn : 2 ≤ n) (hS : QuotientOpen S) :
    Function.Injective (bidualEval (S := S) (k := k)) := by
  intro f g h
  obtain ⟨C,hC⟩ := iso_cover hn hS k
  apply C.power_ext
  intro i
  obtain ⟨E⟩ := hC i
  apply E.bidual_injective (C.isOpen i)
  exact congrArg (fun B : PowerBidual S k => B.restrict (C.sub i)) h

theorem BigCover.bidual_ext (C : BigCover S ι) (hn : 2 ≤ n)
    {B D : PowerBidual S k} (h : ∀ i, B.restrict (C.sub i) = D.restrict (C.sub i)) :
    B = D := by
  apply PowerBidual.ext
  intro T hT ht d
  let V := C.inter T hT ht
  apply V.scalar_ext hn hT
  intro i
  rw [B.natural _ _ _ (V.isOpen i),D.natural _ _ _ (V.isOpen i)]
  have hi : V.piece i ⊆ C.piece i := Set.inter_subset_right
  exact congrArg (fun A : PowerBidual (C.piece i) k =>
    A.app _ (V.isOpen i) hi (d.restrict (V.sub i))) (h i)

theorem bidual_surjective (hn : 2 ≤ n) (hS : QuotientOpen S) :
    Function.Surjective (bidualEval (S := S) (k := k)) := by
  intro B
  obtain ⟨C,hC⟩ := iso_cover hn hS k
  have h (i) : ∃ f : powerModule (C.piece i) k,
      bidualEval f = B.restrict (C.sub i) := by
    obtain ⟨E⟩ := hC i
    exact E.bidual_surjective (C.isOpen i) _
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  have hff : C.PowerCompatible f := by
    intro i j
    apply bidual_injective hn ((C.isOpen i).inter (C.isOpen j))
    rw [← bidualEval_restrict,← bidualEval_restrict,hf i,hf j]; rfl
  obtain ⟨g,hg,_⟩ := C.power_glue f hff
  refine ⟨g,C.bidual_ext hn ?_⟩
  intro i
  rw [bidualEval_restrict,hg i,hf i]

/-- The canonical evaluation to the sheaf double dual is bijective on
every open, including opens meeting the non-free locus. -/
theorem power_reflexive (hn : 2 ≤ n) (hS : QuotientOpen S) (k : ℕ) :
    Function.Bijective (bidualEval (S := S) (k := k)) :=
  ⟨bidual_injective hn hS, bidual_surjective hn hS⟩

noncomputable def reflexiveEquiv (hn : 2 ≤ n) (hS : QuotientOpen S) (k : ℕ) :
    powerModule S k ≃ PowerBidual S k :=
  Equiv.ofBijective _ (power_reflexive hn hS k)

theorem bidualEval_add (f g : powerModule S k) (hT : QuotientOpen T)
    (ht : T ⊆ S) (d : PowerDual T k) :
    (bidualEval (f + g)).app T hT ht d =
      (bidualEval f).app T hT ht d + (bidualEval g).app T hT ht d :=
  map_add (d.app T hT Set.Subset.rfl) (restrictPower ht k f) (restrictPower ht k g)

theorem bidualEval_mul (a : scalarRing S) (f : powerModule S k) (hT : QuotientOpen T)
    (ht : T ⊆ S) (d : PowerDual T k) :
    (bidualEval (LinearMap.toSpanSingleton _ _ f a)).app T hT ht d =
      restrictScalar ht a * (bidualEval f).app T hT ht d :=
  (d.app T hT Set.Subset.rfl).map_smul (restrictScalar ht a) (restrictPower ht k f)

end MirrorPeriods.Index
