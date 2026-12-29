import RealProfile

/-! Bounds for the mass of the weight assigning two units to each real
edge and one to each auxiliary edge. Counting both orientations of the
real edges embeds these units disjointly in the square of primary indices.
-/
namespace QueensUpper
open QueensOrient QueensPerm QueensPadding QueensChain

def twice : AugEdge → Nat
  | .inl _ => 2
  | .inr _ => 1

private theorem both_orientations (k : Nat) : (edges k).length * 2 ≤ 4*k^2 := by
  let oriented := edges k ++ (edges k).map Prod.swap
  have nd : oriented.Nodup := by
    refine List.pairwise_append.mpr ⟨nd_edges k, List.pairwise_map.mpr
      ((nd_edges k).imp fun {_ _} ne eq => ne (by simpa using congrArg Prod.swap eq)), ?_⟩
    intro x hx y hy eq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
    have h := (mem_edges.mp hx).2
    rw [eq] at h
    exact Int.lt_irrefl _ (Int.lt_trans (mem_edges.mp hp).2 h)
  have sub : ∀ p ∈ oriented, p ∈ grid k := by
    intro p hp
    rcases List.mem_append.mp hp with h|h
    · exact (List.mem_filter.mp h).1
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    exact mem_grid.mpr (mem_grid.mp (List.mem_filter.mp hq).1).symm
  have gridLength : (grid k).length = 4*k^2 := by
    rw [grid, flat_length _ (n := 2*k) (by intro _ _; rw [List.length_map,indices_length]),
      indices_length,Nat.pow_two,show 4=2*2 by rfl]
    ac_rfl
  have h := QueensOrient.size_bound nd sub
  unfold oriented at h
  rw [gridLength,List.length_append,List.length_map] at h
  omega

theorem uniform_total (k : Nat) :
    k^2 ≤ total (pool k) twice ∧ total (pool k) twice ≤ 12*k^2 := by
  have aux : (auxPool k).length = 8*k^2 := by
    rw [auxPool,flat_length _ (n := 2*(2*k)) (by intro _ _; rw [List.length_map,indices_length]),
      indices_length,Nat.pow_two,show 8=2*(2*2) by rfl]
    ac_rfl
  have bound := both_orientations k
  rw [pool,total_append,total_map,total_map]
  simp only [twice,total_const,aux,Nat.mul_one]
  omega

#print axioms uniform_total
end QueensUpper
