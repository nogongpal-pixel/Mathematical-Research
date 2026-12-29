import Availability

/-! Reference costs scaled by (K-i)^4. Every next step in an ordered
perfect matching belongs to its current support. -/
namespace QueensPadding
open QueensOrient

instance : Inhabited AugEdge := ⟨.inl (0,0)⟩

def cost (K i : Nat) (q : AugEdge → Nat) (e : AugEdge) : Nat :=
  q e * K ^ arity e * (K-i) ^ (4-arity e)

def active (c : Int) (S history : List AugEdge) : List AugEdge :=
  S.filter (fun e => history.all (free c e))

variable {k : Nat} {c : Int} {X S : List AugEdge}

theorem Perfect.disjoint (hp : Perfect k c X) :
    X.Pairwise (fun a b => free c b a = true) := by
  have p := (List.pairwise_flatMap.mp (hp.prim.symm.nodup (nd_indices k))).2
  have d := (List.pairwise_flatMap.mp (hp.diag.symm.nodup (nd_indices (2*k)))).2
  have j := (List.pairwise_flatMap.mp (hp.aux.symm.nodup (nd_indices k))).2
  refine (List.pairwise_and_iff.mpr ⟨p,List.pairwise_and_iff.mpr ⟨d,j⟩⟩).imp ?_
  intro a b h
  apply free_iff.mpr
  intro v hb ha
  rcases v with x|(x|x)
  · exact h.1 x ha x hb rfl
  · exact h.2.1 x ha x hb rfl
  · exact h.2.2 x ha x hb rfl

theorem chosen_active (hc : c=0 ∨ c=1)
    (sup : ∀ X ∈ ordered k c, ∀ e ∈ X, e ∈ S) :
    ∀ X ∈ ordered k c, ∀ i, i < 3*k → X[i]?.getD default ∈ active c S (X.take i) := by
  intro X hX i hi
  have le : i < X.length := by rw [(ordered_properties hc hX).2]; exact hi
  rw [List.getElem?_eq_getElem le, Option.getD_some]
  refine List.mem_filter.mpr ⟨sup X hX _ (List.getElem_mem le),List.all_eq_true.mpr ?_⟩
  intro a ha
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ha
  rw [List.getElem_take]
  rw [List.length_take] at hj
  exact List.pairwise_iff_getElem.mp (ordered_perfect hc hX).disjoint j i
    (by omega) le (by omega)

#print axioms chosen_active
end QueensPadding
