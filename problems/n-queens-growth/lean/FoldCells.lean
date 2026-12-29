import FoldBase

namespace QueensFold
open QueensGrid QueensGeometry QueensOrient QueensChain QueensMass QueensPadding QueensUpper
open QueensGreedy (primaryScore labelScore)
variable {k N D C : Nat} {X : Matrix} {c : Int} {e : Cell}

theorem cells_length (c : Int) (e : Cell) : (cells c e).length = 8 := by
  rw [cells,List.length_map]
  rfl

theorem visited_nd (hc : c=0 ∨ c=1) (k : Nat) : (visited k c).Nodup := by
  have nd := lifted_nodup hc k
  rw [lifted,List.map_append,rings_positions] at nd
  have t := (List.pairwise_append.mp nd).1
  have eq : visited k c = ((edges k).flatMap (positions c)).map (shift c) := by
    simp [visited,cells,List.map_flatMap,Function.comp_def]
    rfl
  rw [eq]
  apply List.pairwise_map.mpr
  apply t.imp
  intro x y ne he
  simp [shift] at he
  exact ne (Prod.ext he.1 he.2)

theorem visited_sub (h : Crop k N D C X c) : visited k c ⊆ squareCells N := by
  have even := h.even
  have size := h.size
  have hc := h.hc
  let P := fun x : Int => AxisN N (x+(1-c))
  have good (i : Int) (lo : 1≤i) (hi : i≤2*(k:Int)) : P (2*i-c) ∧ P (-(2*i-c)) :=
    ⟨⟨((N/2:Nat):Int)+i+(1-c), by omega⟩,⟨((N/2:Nat):Int)-i+1,by omega⟩⟩
  intro p hp
  obtain ⟨e,he,hm⟩ := List.mem_flatMap.mp hp
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
  obtain ⟨⟨ha,hb,hd,hh,_⟩,_⟩ := mem_edges.mp he
  obtain ⟨a,b⟩ := good _ ha hb
  obtain ⟨d,f⟩ := good _ hd hh
  exact square_mem.mpr (oct_inside (P:=P) a b d f hx)

theorem edge_bounds (h : Crop k N D C X c) (he : e∈edges k) :
    8 ≤ W X c e ∧ W X c e ≤ 8*C := by
  have t (p : Cell) (hp : p∈cells c e) := h.full p (visited_sub h (List.mem_flatMap.mpr ⟨e,he,hp⟩))
  have l : total (cells c e) (fun _ => 1) ≤ W X c e := total_le fun p hp => (t p hp).1
  have u : W X c e ≤ total (cells c e) (fun _ => C) := total_le fun p hp => (t p hp).2
  rw [total_const,cells_length,Nat.mul_one] at l
  rw [total_const,cells_length] at u
  exact ⟨l,u⟩

theorem S_bounds (h : Crop k N D C X c) (hk : 0<k)
    (primary : ∀j∈indices k, let L:=primaryScore (edges k) (W X c) j
                             L ≤4*D ∧ 4*D ≤ L + C*(4*N-8*(2*k-1))) :
    S k X c ≤ k*(4*D) ∧ k*(4*D) ≤ S k X c + k*(C*(4*N-8*(2*k-1))) := by
  let f : QueensGreedy.Density k := ⟨1,by decide,W X c,fun e he =>
    Nat.mul_pos (by have := (edge_bounds h he).1; omega) (Nat.pow_pos (by omega)),fun _=>false⟩
  let F := primaryScore (edges k) (W X c)
  have eq : total (indices k) F = 2*S k X c := QueensGreedy.primary_sum f
  have u : total (indices k) F ≤ total (indices k) (fun _ => 4*D) :=
    total_le fun j hj => (primary j hj).1
  have l : total (indices k) (fun _ => 4*D) ≤ total (indices k) (fun j => F j + C*(4*N-8*(2*k-1))) :=
    total_le fun j hj => (primary j hj).2
  rw [eq,total_const,indices_length] at u
  rw [total_add,eq,total_const,total_const,indices_length] at l
  simp only [Nat.mul_assoc 2 k] at u l
  omega
end QueensFold
