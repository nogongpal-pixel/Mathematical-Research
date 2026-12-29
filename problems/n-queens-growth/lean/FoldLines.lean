import FoldSquare
import FoldCells

/-!
# Cropped line estimates

A signed primary index corresponds to two rows and two columns. The
omitted mass is bounded by charging each missing cell the common cap.
The argument uses complementary weights so no full line needs to be
enumerated after deleting the cells of the crop.
-/
namespace QueensFold
open QueensGrid QueensGeometry QueensOrient QueensChain QueensPadding QueensMass
open QueensGreedy (primaryScore)

variable {k N D C : Nat} {X : Matrix} {c j d : Int}

private theorem retained_count (hc : c=0 ∨ c=1) (hj : j ∈ indices k) (C : Nat) :
    C*(8*(2*k-1)) ≤ total (visited k c) (axialHit c j (fun _ => C)) := by
  rw [axial_visited hc hj]
  simp only [total_const,cells_length]
  rw [show C*(8*(2*k-1)) = (2*k-1)*(8*C) by ac_rfl]
  exact degree_lower hj (8*C)


theorem primary_bounds (h : Crop k N D C X c) (hj : j ∈ indices k) :
    let L := primaryScore (edges k) (W X c) j
    L ≤ 4*D ∧ 4*D ≤ L + C*(4*N-8*(2*k-1)) := by
  have monotone (w : Cell → Nat) :
      total (visited k c) (axialHit c j w) ≤ total (squareCells N) (axialHit c j w) :=
    total_subset (visited_nd h.hc k) (fun _ hp => visited_sub h hp) _
  have cap (p : Cell) (hp : p ∈ squareCells N) := (h.full p hp).2
  have all := axial_complement cap c j
  have part := axial_complement (xs:=visited k c) (w:=point X) (C:=C)
    (fun p hp => cap p (visited_sub h hp)) c j
  have lo := retained_count h.hc hj C
  have up := monotone (point X)
  have miss := monotone (fun p => C-point X p)
  rw [axial_square h hj,axial_square_const h hj] at all
  rw [axial_square h hj] at up
  dsimp only
  unfold W
  rw [← axial_visited h.hc hj (point X),Nat.mul_sub]
  exact ⟨up,by omega⟩

theorem use_le (h : Crop k N D C X c) (hd : d ∈ indices (2*k)) :
    use k X c d ≤ diagSum X c d := by
  rw [← diag_visited h.hc hd,← diag_square h]
  exact total_subset (visited_nd h.hc k) (fun _ hp => visited_sub h hp) _

#print axioms primary_bounds
#print axioms use_le
end QueensFold
