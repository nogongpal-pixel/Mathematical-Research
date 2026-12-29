import Marginal

/-! Candidate pool for the padded perfect matching sample space. -/
namespace QueensPadding
open QueensOrient QueensPerm

def auxPool (k : Nat) := (indices k).flatMap fun a => (indices (2*k)).map fun d => (a,d)
def pool (k : Nat) : List AugEdge := (edges k).map Sum.inl ++ (auxPool k).map Sum.inr

variable {k : Nat} {c : Int} {e : AugEdge}

theorem nd_auxPool (k : Nat) : (auxPool k).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨fun a _ =>
    List.pairwise_map.mpr ((nd_indices (2*k)).imp fun {_ _} ne h => ne (Prod.mk.inj h).2),
    (nd_indices k).imp ?_⟩
  intro i j ne x hx y hy h
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
  exact ne (Prod.mk.inj h).1

theorem nd_pool (k : Nat) : (pool k).Nodup := by
  refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr ((nd_edges k).imp
    (fun {_ _} ne h => ne (Sum.inl.inj h))),List.pairwise_map.mpr ((nd_auxPool k).imp
    (fun {_ _} ne h => ne (Sum.inr.inj h))),?_⟩
  intro x hx y hy h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  contradiction

theorem mem_pool : e ∈ pool k ↔ Allowed k e := by
  rcases e with p|⟨a,d⟩ <;> simp [pool, Allowed, auxPool]

theorem pool_sup (hc : c=0 ∨ c=1) :
    ∀ X ∈ ordered k c, ∀ e ∈ X, e ∈ pool k :=
  fun _ hX _ he => mem_pool.mpr ((ordered_perfect hc hX).allowed _ he)

theorem pool_length (k : Nat) : (pool k).length ≤ 12*k^2 := by
  have gridLength : (grid k).length = 4*k^2 := by
    rw [grid, flat_length _ (n := 2*k) (by intro a _; rw [List.length_map,indices_length]),
      indices_length,Nat.pow_two,show 4=2*2 by rfl]
    ac_rfl
  have edgeBound : (edges k).length ≤ 4*k^2 := by
    rw [← gridLength]
    exact List.length_filter_le _ _
  have auxLength : (auxPool k).length = 8*k^2 := by
    rw [auxPool, flat_length _ (n := 2*(2*k)) (by intro a _; rw [List.length_map,indices_length]),
      indices_length,Nat.pow_two,show 8=2*(2*2) by rfl]
    ac_rfl
  rw [pool,List.length_append,List.length_map,List.length_map,auxLength]
  omega

end QueensPadding
