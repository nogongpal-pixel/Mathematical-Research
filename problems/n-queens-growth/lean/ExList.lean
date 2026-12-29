import Padding
import Labels

/-! At a fixed real edge there are at most nine candidates sharing
two of its vertices, including the edge itself. At an auxiliary edge
only that edge can share two vertices. Invalid and repeated candidates
may remain in this overcounting list. -/
namespace QueensPadding
open QueensGeometry QueensOrient

def neighbors (c : Int) : AugEdge → List AugEdge
  | .inl q => (.inl q) :: [q.1,q.2].flatMap (fun a =>
    (two c q).flatMap (fun d =>
      (QueensLabels.partners c a d).map (fun b => .inl (canon (a,b)))))
  | .inr q => [.inr q]

theorem neighbors_length (c : Int) (q : Edge) :
    (neighbors c (.inl q)).length = 9 := by
  simp [neighbors, two, QueensLabels.partners]

theorem neighbors_self (c : Int) (e : AugEdge) : e ∈ neighbors c e := by
  cases e <;> exact List.mem_cons_self

variable {c a d f : Int} {k : Nat} {p q : Edge}

private theorem labels_valid (hp : p ∈ edges k) : QueensLabels.Valid (k:Int) p.1 p.2 :=
  let h := mem_edges.mp hp
  ⟨h.1.1,h.2,h.1.2.2.2.1⟩

private theorem uses_of_label (hp : p ∈ edges k) (hd : Label c p d) :
    QueensLabels.Uses c p.1 p.2 d := by
  have lt := (mem_edges.mp hp).2
  unfold Label at hd
  unfold QueensLabels.Uses
  omega

theorem neighbors_labels (hc : c = 0 ∨ c = 1) (hp : p ∈ edges k) (hq : q ∈ edges k)
    (ne : d ≠ f) (pd : Label c p d) (pf : Label c p f)
    (qd : Label c q d) (qf : Label c q f) :
    Sum.inl p ∈ neighbors c (.inl q) := by
  have h := QueensLabels.labels_determine_edge hc (labels_valid hp) (labels_valid hq) ne
    (uses_of_label hp pd) (uses_of_label hp pf) (uses_of_label hq qd) (uses_of_label hq qf)
  rw [Prod.ext h.1 h.2]
  exact neighbors_self c _

theorem neighbors_primary (hp : p ∈ edges k) (hq : q ∈ edges k)
    (ne : d ≠ f) (pd : Primary p d) (pf : Primary p f)
    (qd : Primary q d) (qf : Primary q f) :
    Sum.inl p ∈ neighbors c (.inl q) := by
  have x := (mem_edges.mp hp).2
  have y := (mem_edges.mp hq).2
  unfold Primary at pd pf qd qf
  have eq : p = q := Prod.ext (by omega) (by omega)
  rw [eq]
  exact neighbors_self c _

theorem neighbors_both (hc : c = 0 ∨ c = 1) (hp : p ∈ edges k)
    (pa : Primary p a) (pd : Label c p d) (qa : Primary q a) (qd : Label c q d) :
    Sum.inl p ∈ neighbors c (.inl q) := by
  refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨a,
    by simpa [Primary] using qa,List.mem_flatMap.mpr ⟨d,mem_two.mpr qd, List.mem_map.mpr ?_⟩⟩)
  have v := labels_valid hp
  have uses := uses_of_label hp pd
  unfold QueensLabels.Valid at v
  unfold QueensLabels.Uses at uses
  rcases pa with rfl|rfl
  · refine ⟨p.2,QueensLabels.endpoint_mem hc (by omega) ?_,congrArg Sum.inl ?_⟩
    · unfold QueensLabels.Incident
      omega
    · simp only [canon,key,Prod.ext_iff]
      omega
  · refine ⟨p.1,QueensLabels.endpoint_mem hc (by omega) ?_,congrArg Sum.inl ?_⟩
    · unfold QueensLabels.Incident
      omega
    · simp only [canon,key,Prod.ext_iff]
      omega
end QueensPadding
