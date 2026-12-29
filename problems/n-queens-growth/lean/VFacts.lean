import VBase

namespace QueensV
open QueensGeometry QueensGreedy QueensOrient QueensChain QueensSwitch QueensWalk
variable {c j : Int} {k : Nat} {x e : Cell}

theorem verts_length (c : Int) (e : Cell) : (verts c e).length = 4 := rfl

theorem verts_nd (hc : c=0 ∨ c=1) (he : e ∈ edges k) : (verts c e).Nodup := by
  have h := mem_edges.mp he
  unfold Valid at h
  simp [verts,first,second]
  omega

theorem primary_iff : (false,j) ∈ verts c e ↔ Primary e j := by
  simp [verts,Primary]

theorem label_iff (he : e ∈ edges k) : (true,j) ∈ verts c e ↔ Label c e j := by
  simpa [verts,edgeLabels] using (labels_iff (c := c) (d := j) he)

theorem apart_iff (hx : x ∈ edges k) (he : e ∈ edges k) :
    Apart c x e ↔ ∀ v ∈ verts c x, v ∉ verts c e := by
  constructor
  · rintro h ⟨b,j⟩
    cases b with
    | false => simpa only [primary_iff] using h.1 j
    | true => simpa only [label_iff hx,label_iff he] using h.2 j
  intro h
  exact ⟨fun i a b => h _ (primary_iff.mpr a) (primary_iff.mpr b),
    fun d a b => h _ ((label_iff hx).mpr a) ((label_iff he).mpr b)⟩

theorem moves_edge {p : List Cell} (h : e ∈ moves k c p) : e ∈ edges k :=
  (mem_boardMoves.mp h).2.1

theorem nd_moves (k : Nat) (c : Int) (p : List Cell) : (moves k c p).Nodup :=
  (nd_edges k).filter _

end QueensV
