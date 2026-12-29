import CompletionBase

/-! The local switch. Only pairs of free primary vertices are considered.
Both orders of the same selected edge are allowed as candidates. -/

namespace QueensCompletion
open QueensGeometry QueensOrient

abbrev UsesEither (c a b : Int) (t : Cell) (d : Int) : Prop :=
  Label c (a,t.1) d ∨ Label c (b,t.2) d

abbrev Orients (t p : Cell) : Prop := t = p ∨ t = p.swap

structure Candidate (c : Int) (M : List Cell) (a b : Int) (t : Cell) : Prop where
  selected : ∃ p ∈ M, Orients t p
  separated : ∀ d, Label c (a,t.1) d → Label c (b,t.2) d → False
  fresh : ∀ d, UsesEither c a b t d → Unused c M d

/-- Carry out a switch on the selected edge p in orientation t. -/
def replaceOne (M : List Cell) (a b : Int) (p t : Cell) : List Cell :=
  (a,t.1) :: (b,t.2) :: M.erase p

variable {k : Nat} {c a b z : Int} {M : List Cell} {p q t : Cell}

theorem orient_primary (rot : Orients t p) : Primary t z ↔ Primary p z := by
  rcases rot with rfl|rfl
  · exact Iff.rfl
  simp [Primary,or_comm]

theorem orient_valid (rot : Orients t p) (hp : Valid k p) : Valid k t := by
  rcases rot with rfl|rfl
  · exact hp
  exact ⟨hp.2.2.1,hp.2.2.2.1,hp.1,hp.2.1, Ne.symm hp.2.2.2.2⟩

theorem candidate_valid (hm : Pack k c M) (cand : Candidate c M a b t) :
    Valid k t := by
  obtain ⟨p,hp,rot⟩ := cand.selected
  exact orient_valid rot (hm.bounds p hp)

theorem free_before (rot : Orients t p) (hz : Free (replaceOne M a b p t) z) :
    Free M z := by
  intro q hq h
  by_cases eq : q = p
  · subst q
    rcases (orient_primary rot).mpr h with ha|hb
    · exact hz (a,t.1) (by simp [replaceOne]) (.inr ha)
    exact hz (b,t.2) (by simp [replaceOne]) (.inr hb)
  exact hz q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    ((List.mem_erase_of_ne eq).mpr hq))) h

theorem step_size (hp : p ∈ M) :
    (replaceOne M a b p t).length = M.length + 1 := by
  have pos := List.length_pos_of_mem hp
  simp only [replaceOne,List.length_cons,List.length_erase_of_mem hp]
  omega

theorem pack_step (hm : Pack k c M) (ha : InRange k a) (hb : InRange k b)
    (ne : a ≠ b) (fa : Free M a) (fb : Free M b)
    (cand : Candidate c M a b t) (hp : p ∈ M) (rot : Orients t p) :
    Pack k c (replaceOne M a b p t) := by
  have ht := orient_valid rot (hm.bounds p hp)
  have ha' := mt (orient_primary (z := a) rot).mp (fa p hp)
  have hb' := mt (orient_primary (z := b) rot).mp (fb p hp)
  have away : ∀ q ∈ M.erase p, ∀ i, Primary t i → Primary q i → False := by
    intro q hq i hi hj
    have neq : p ≠ q := fun eq => (pack_unique hm).not_mem_erase (a := p) (eq.symm ▸ hq)
    exact (edges_apart hm.apart hp (List.mem_of_mem_erase hq) neq).1 i
      ((orient_primary rot).mp hi) hj
  constructor
  · intro q hq
    rcases List.mem_cons.mp hq with hq|hq
    · subst q
      exact ⟨ha.1,ha.2,ht.1,ht.2.1,fun h => ha' (.inl h)⟩
    rcases List.mem_cons.mp hq with hq|hq
    · subst q
      exact ⟨hb.1,hb.2,ht.2.2.1,ht.2.2.2.1,fun h => hb' (.inr h)⟩
    exact hm.bounds q (List.mem_of_mem_erase hq)
  refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_,hm.apart.erase p⟩⟩
  · intro q hq
    rcases List.mem_cons.mp hq with hq|hq
    · subst q
      refine ⟨?_,cand.separated⟩
      intro i hi hj
      simp only [Primary] at hi hj ha' hb'
      have hn := ht.2.2.2.2
      omega
    have hq' := List.mem_of_mem_erase hq
    refine ⟨?_, fun d hd => cand.fresh d (.inl hd) q hq'⟩
    intro i hi hj
    rcases hi with hi|hi
    · exact fa q hq' (by subst i; exact hj)
    exact away q hq i (.inl hi) hj
  · intro q hq
    have hq' := List.mem_of_mem_erase hq
    refine ⟨?_, fun d hd => cand.fresh d (.inr hd) q hq'⟩
    intro i hi hj
    rcases hi with hi|hi
    · exact fb q hq' (by subst i; exact hj)
    exact away q hq i (.inr hi) hj

end QueensCompletion
