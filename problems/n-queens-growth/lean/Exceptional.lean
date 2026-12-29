import ExList
import PaddingCover

/-!
# The linear bound on exceptional exposure candidates

An edge is exceptional if at least two of its distinct vertices are
covered by a single member of the completed matching. Real members
have a nine-entry covering list and dummy members a singleton.
-/

namespace QueensPadding
open QueensGeometry QueensOrient

abbrev Vertex := Sum Int (Sum Int Int)

def Touches (c : Int) (e : AugEdge) : Vertex → Prop
  | .inl a => a ∈ primaries e
  | .inr (.inl d) => d ∈ labels c e
  | .inr (.inr j) => j ∈ dummies e

def ShareTwo (c : Int) (e q : AugEdge) : Prop :=
  ∃ u v, u ≠ v ∧ Touches c e u ∧ Touches c e v ∧ Touches c q u ∧ Touches c q v

def Exceptional (c : Int) (M : List AugEdge) (e : AugEdge) : Prop :=
  ∃ q ∈ M, ShareTwo c e q

variable {k : Nat} {c : Int} {p q : AugEdge} {M S : List AugEdge}

theorem neighbors_complete (hc : c = 0 ∨ c = 1)
    (hp : Allowed k p) (hq : Allowed k q) (h : ShareTwo c p q) :
    p ∈ neighbors c q := by
  obtain ⟨u,v,ne,pu,pv,qu,qv⟩ := h
  rcases p with p|p <;> rcases q with q|q <;>
    rcases u with u|(u|u) <;> rcases v with v|(v|v) <;>
    simp [Touches,primaries,dummies,labels,mem_two,Allowed] at hp hq pu pv qu qv ne
  · exact neighbors_primary hp hq ne pu pv qu qv
  · exact neighbors_both hc hp pu pv qu qv
  · exact neighbors_both hc hp pv pu qv qu
  · exact neighbors_labels hc hp hq ne pu pv qu qv
  · exact (ne (qu.trans qv.symm)).elim
  · exact (ne (pu.trans pv.symm)).elim
  · exact (ne (pu.trans pv.symm)).elim
  · have he : p = q := Prod.ext (pv.symm.trans qv) (pu.symm.trans qu)
    rw [he]
    exact neighbors_self c _
  · have he : p = q := Prod.ext (pu.symm.trans qu) (pv.symm.trans qv)
    rw [he]
    exact neighbors_self c _
  · exact (ne (pu.trans pv.symm)).elim

theorem exceptional_cover_length (hc : c = 0 ∨ c = 1) (hm : M ∈ padded k c) :
    (M.flatMap (neighbors c)).length = 11*k := by
  obtain ⟨ps,hp,hy⟩ := mem_padded.mp hm
  obtain ⟨us,hu,rfl⟩ := mem_completions.mp hy
  have hl := hu.length_eq.trans (unused_length hc hp)
  rw [pad,List.flatMap_append,List.length_append,
      QueensPerm.flat_length _ (n := 9) (by
        intro a ha
        obtain ⟨q,_,rfl⟩ := List.mem_map.mp ha
        exact neighbors_length c q),
      QueensPerm.flat_length _ (n := 1) (by
        intro a ha
        obtain ⟨q,_,rfl⟩ := List.mem_map.mp ha
        rfl), List.length_map,List.length_map,List.length_zip,indices_length,hl,
      (mem_pairings.mp hp).1]
  omega

theorem exceptional_bound (hc : c = 0 ∨ c = 1) (hm : M ∈ padded k c)
    (nd : S.Nodup)
    (ex : ∀ e ∈ S, Allowed k e ∧ Exceptional c M e) : S.length ≤ 11*k := by
  rw [← exceptional_cover_length hc hm]
  refine size_bound nd ?_
  intro e he
  obtain ⟨ok,q,hq,share⟩ := ex e he
  exact List.mem_flatMap.mpr ⟨q,hq,neighbors_complete hc ok
    ((padded_perfect hc hm).allowed q hq) share⟩

theorem ordered_exceptional_bound (hc : c = 0 ∨ c = 1) (hm : M ∈ ordered k c)
    (nd : S.Nodup)
    (ex : ∀ e ∈ S, Allowed k e ∧ Exceptional c M e) : S.length ≤ 11*k := by
  obtain ⟨N,hN,perm⟩ := mem_ordered.mp hm
  refine exceptional_bound hc hN nd ?_
  intro e he
  obtain ⟨ok,q,hq,share⟩ := ex e he
  exact ⟨ok,q,perm.mem_iff.mp hq,share⟩

#print axioms exceptional_bound
#print axioms ordered_exceptional_bound
end QueensPadding
