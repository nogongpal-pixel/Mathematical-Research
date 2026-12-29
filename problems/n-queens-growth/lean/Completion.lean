import CompletionLoss

/-!
# Deterministic completion by switches

If a partial matching lacks r edges and there are at least 18r distinct
oriented candidates for each pair of uncovered primary indices, then a full
matching can be reached in r switches. The reconstruction script records
one deleted and two inserted edges per switch. From a final matching and
this script the initial unordered matching is uniquely determined.
-/

namespace QueensCompletion
open QueensGeometry QueensOrient

def Rich (k : Nat) (c : Int) (M : List Cell) : Prop :=
  ∀ a b, InRange k a → InRange k b → a ≠ b → Free M a → Free M b →
    ∃ C, Candidates c M a b C ∧ 18 * (k - M.length) ≤ C.length

/-- A script entry specifies the edge deleted and then both edges inserted. -/
abbrev Entry := Cell × Cell × Cell
abbrev Bounded (k : Nat) (e : Entry) := Valid k e.1 ∧ Valid k e.2.1 ∧ Valid k e.2.2

/-- The interpreter reads the entries in reverse chronological order. -/
def recover (N : List Cell) : List Entry → List Cell
  | [] => N
  | (p,x,y) :: s => p :: (((recover N s).erase x).erase y)

variable {k r : Nat} {c a b : Int} {M N : List Cell} {p t : Cell}


private theorem myeq {α : Type} (i j : BEq α) [l : @LawfulBEq α i] [r : @LawfulBEq α j] : i = j := by
  have H : @BEq.beq α i = @BEq.beq α j := by
    funext a b
    exact Bool.eq_iff_iff.mpr ((@beq_iff_eq α i l a b).trans (@beq_iff_eq α j r a b).symm)
  cases i
  cases j
  exact congrArg BEq.mk H


theorem cell_erase {l : List Cell} {p : Cell} :
  @List.erase Cell instBEqOfDecidableEq l p = l.erase p := by
    exact congrArg (fun i : BEq Cell => @List.erase Cell i l p) (myeq _ _)

theorem recover_step {script : List Entry}
    (hp : p ∈ M)
    (later : (replaceOne M a b p t).Perm (recover N script)) :
    M.Perm (recover N ((p,(a,t.1),(b,t.2)) :: script)) := by
  have h := (later.erase (a,t.1)).erase (b,t.2)
  simp only [replaceOne, List.erase_cons_head] at h
  rw [cell_erase,cell_erase] at h
  have h' := List.perm_cons_erase hp
  rw [cell_erase] at h'
  exact h'.trans (h.cons p)

theorem rich_step (par : c = 0 ∨ c = 1) (hm : Pack k c M)
    (rich : Rich k c M) (small : M.length < k)
    (hp : p ∈ M) (rot : Orients t p) (u v : Int) :
    Rich k c (replaceOne M u v p t) := by
  intro a b ha hb ne fa fb
  obtain ⟨C,hc,large⟩ := rich a b ha hb ne (free_before rot fa) (free_before rot fb)
  obtain ⟨D,_,hd,loss⟩ := bounded_loss par hm hc p t u v
  refine ⟨D,hd,?_⟩
  rw [step_size hp]
  omega

theorem complete (par : c = 0 ∨ c = 1) (hm : Pack k c M)
    (deficit : M.length + r = k) (rich : Rich k c M) :
    ∃ N : List Cell, ∃ script : List Entry,
      N.length = k ∧ Pack k c N ∧ Matching k c (fun p => p ∈ N) ∧
      script.length = r ∧ (∀ e ∈ script, Bounded k e) ∧
      M.Perm (recover N script) := by
  induction r generalizing M with
  | zero =>
    have size : M.length = k := by omega
    exact ⟨M,[],size,hm,full hm size,rfl,by simp,.refl _⟩
  | succ r ih =>
    have small : M.length < k := by omega
    obtain ⟨a,b,ha,hb,ne,fa,fb⟩ := free_pair small
    obtain ⟨C,hc,large⟩ := rich a b ha hb ne fa fb
    obtain ⟨t,ht⟩ := List.length_pos_iff_exists_mem.mp (show 0 < C.length by omega)
    have cand := hc.valid t ht
    obtain ⟨p,hp,rot⟩ := cand.selected
    have pack := pack_step hm ha hb ne fa fb cand hp rot
    have good := rich_step par hm rich small hp rot a b
    have def' : (replaceOne M a b p t).length + r = k := by rw [step_size hp]; omega
    obtain ⟨N,s,len,hn,perfect,ls,ok,undo⟩ := ih pack def' good
    refine ⟨N,(p,(a,t.1),(b,t.2))::s,len,hn,perfect,by simp [ls],?_,recover_step hp undo⟩
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · exact ⟨hm.bounds p hp,pack.bounds _ (by simp [replaceOne]),
        pack.bounds _ (by simp [replaceOne])⟩
    exact ok e he

theorem same_record {M' : List Cell} {s : List Entry}
    (fromM : M.Perm (recover N s)) (fromM' : M'.Perm (recover N s)) : M.Perm M' :=
  fromM.trans fromM'.symm

#print axioms bounded_loss
#print axioms complete
#print axioms same_record

end QueensCompletion
