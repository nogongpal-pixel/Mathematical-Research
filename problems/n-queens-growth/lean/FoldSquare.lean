import FoldSelectors

/-! Four physical lines on the entire larger square, and a count of
the cells retained among those lines. -/
namespace QueensFold
open QueensGrid QueensGeometry QueensOrient QueensChain QueensPadding QueensMass
open QueensGreedy (primaryScore)

variable {k N D C : Nat} {X : Matrix} {c i j : Int}

theorem signed_axes (h : Crop k N D C X c) (hj : j ∈ indices k) :
    AxisN N (2*j-c+(1-c)) ∧ AxisN N (-(2*j-c)+(1-c)) := by
  have even := h.even
  have size := h.size
  have hc := h.hc
  have ind := mem_indices.mp hj
  constructor
  · exact ⟨j-c+1+(N/2:Nat),by omega⟩
  exact ⟨-j+1+(N/2:Nat),by omega⟩

theorem axial_square (h : Crop k N D C X c) (hj : j ∈ indices k) :
    total (squareCells N) (axialHit c j (point X)) = 4*D := by
  obtain ⟨pos,neg⟩ := signed_axes h hj
  unfold axialHit
  simp only [total_add,full_load h.ok Prod.fst,full_load h.ok Prod.snd]
  rw [h.ok.rows _ pos,h.ok.rows _ neg,h.ok.columns _ pos,h.ok.columns _ neg]
  omega

theorem diag_square (h : Crop k N D C X c) (d : Int) :
    total (squareCells N) (diagHit c d (point X)) = diagSum X c d := by
  unfold diagHit diagSum
  simp only [total_add,full_load h.ok diag,full_load h.ok plusLine]

private theorem const_fiber (hi : AxisN N i) (C : Nat) :
    total (coordinates N) (fun x => total (coordinates N)
      (fun _ => if x = i then C else 0)) = N*C := by
  have len : (coordinates N).length = N := by simp [coordinates]
  simp only [total_const,len]
  calc
    _ = total (coordinates N) (fun x => indicator x i * (N*C)) := by
      apply total_congr
      intro x _
      by_cases h : x=i <;> simp [h,indicator]
    _ = _ := by rw [total_mul,unique_hit (coord_nd N) (coord_mem.mpr hi),Nat.one_mul]

theorem axial_square_const (h : Crop k N D C X c) (hj : j ∈ indices k) :
    total (squareCells N) (axialHit c j (fun _ => C)) = C*(4*N) := by
  obtain ⟨pos,neg⟩ := signed_axes h hj
  simp only [axialHit,total_add,squareCells,total_flatMap,total_map]
  rw [const_fiber pos,const_fiber neg]
  conv =>
    lhs
    rhs
    lhs
    rw [interchange,const_fiber pos]
  conv =>
    lhs
    rhs
    rhs
    rw [interchange,const_fiber neg]
  rw [Nat.mul_comm C, Nat.mul_assoc]
  omega

theorem degree_lower (hj : j ∈ indices k) (A : Nat) :
    (2*k-1)*A ≤ primaryScore (edges k) (fun _ => A) j := by
  let ns := ((indices k).erase j).map (fun i => canon (i,j))
  have nd : ns.Nodup := by
    apply List.pairwise_map.mpr
    apply ((nd_indices k).erase j).imp
    intro i l ne eq
    apply ne
    have both := Prod.mk.inj eq
    simp only [key] at both
    omega
  have sub : ∀ e ∈ ns, e ∈ edges k := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    have ne : i ≠ j := fun eq => (nd_indices k).not_mem_erase (eq ▸ hi)
    have iin := mem_indices.mp (List.mem_of_mem_erase hi)
    have jin := mem_indices.mp hj
    apply mem_edges.mpr
    simp only [canon,key,Valid]
    omega
  have le := total_subset nd sub (fun e => if Primary e j then A else 0)
  have incident (e : Cell) (he : e ∈ ns) : Primary e j := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    exact (primary_canon _ _).mpr (.inr rfl)
  rw [total_congr (g:=fun _ => A) (fun e he => if_pos (incident e he)),total_const,
    show ns.length = 2*k-1 by unfold ns; rw [List.length_map,List.length_erase_of_mem hj,indices_length]] at le
  exact le

end QueensFold
