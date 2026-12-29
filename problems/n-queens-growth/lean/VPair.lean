import Labels
import Orient

/-!
# Candidate edges through a prescribed pair of vertices

A pair of primaries or of distinct labels determines one candidate.
For the mixed case the two-element partner list suffices. The upper
bound of three used below leaves room to use the same constants as the
one-step drift estimates.
-/
namespace QueensV
open QueensGeometry QueensOrient

private def mixed (c a d : Int) : List Cell :=
  (QueensLabels.partners c a d).map (fun z => (min a z, max a z))

def catalogue (c : Int) : Bool × Int → Bool × Int → List Cell
  | (false,a), (false,b) => [(min a b, max a b)]
  | (false,a), (true,d) => mixed c a d
  | (true,d), (false,a) => mixed c a d
  | (true,d), (true,g) =>
    [((max d g - min d g + c)/2, (max d g + min d g + c)/2)]

theorem catalogue_bound (c : Int) (u v : Bool × Int) :
    (catalogue c u v).length ≤ 3 := by
  rcases u with ⟨a,x⟩
  rcases v with ⟨b,y⟩
  cases a <;> cases b <;> simp [catalogue,mixed,QueensLabels.partners]

abbrev onEdge (c : Int) (e : Cell) (u : Bool × Int) : Prop :=
  if u.1 then QueensLabels.Uses c e.1 e.2 u.2 else Primary e u.2

variable {k : Nat} {c a d : Int} {e : Cell} {u v : Bool × Int}

private theorem mixed_mem (hc : c=0 ∨ c=1) (he : e ∈ edges k)
    (ha : Primary e a) (hd : QueensLabels.Uses c e.1 e.2 d) : e ∈ mixed c a d := by
  have h := mem_edges.mp he
  unfold Valid at h
  unfold QueensLabels.Uses at hd
  apply List.mem_map.mpr
  rcases ha with rfl|rfl
  · refine ⟨e.2,QueensLabels.endpoint_mem hc (by omega) ?_,Prod.ext ?_ ?_⟩
    · unfold QueensLabels.Incident; omega
    · dsimp only; omega
    · dsimp only; omega
  · refine ⟨e.1,QueensLabels.endpoint_mem hc (by omega) ?_,Prod.ext ?_ ?_⟩
    · unfold QueensLabels.Incident; omega
    · dsimp only; omega
    · dsimp only; omega

theorem catalogue_mem (hc : c=0 ∨ c=1) (he : e ∈ edges k) (ne : u ≠ v)
    (hu : onEdge c e u) (hv : onEdge c e v) : e ∈ catalogue c u v := by
  have h := mem_edges.mp he
  unfold Valid at h
  rcases u with ⟨a,x⟩
  rcases v with ⟨b,y⟩
  cases a <;> cases b <;> simp only [onEdge, Bool.false_eq_true,if_false,if_true] at hu hv
  · have neq : x ≠ y := fun eq => ne (by rw [eq])
    simp only [catalogue,List.mem_singleton,Prod.ext_iff]
    unfold Primary at hu hv
    omega
  · exact mixed_mem hc he hu hv
  · exact mixed_mem hc he hv hu
  · have neq : x ≠ y := fun eq => ne (by rw [eq])
    unfold QueensLabels.Uses at hu hv
    rw [catalogue,List.mem_singleton]
    apply Prod.ext <;> dsimp only <;> omega

end QueensV
