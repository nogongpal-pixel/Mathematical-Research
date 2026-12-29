import FoldCells

/-!
# Cell moment after folding

Entropy on a group of eight entries bounds the extra moment of their
sum by a power of eight. The cropped-out cells have moment factors at
least one and hence can be restored in the upper bound.
-/
namespace QueensFold
open QueensGrid QueensGeometry QueensOrient QueensChain QueensMass QueensUpper

theorem mult_subset {α : Type} [DecidableEq α] {xs ys : List α} (nd : xs.Nodup)
    (ny : ys.Nodup) (sub : xs ⊆ ys) (f : α → Nat) (pos : ∀ y ∈ ys, 0 < f y) :
    mult xs f ≤ mult ys f := by
  rw [letter_product _ ny _ _ (fun _ h => sub h)]
  apply mult_mono
  intro x hx
  rcases hits_le nd x with eq|eq
  · rw [eq,Nat.pow_zero]
    exact pos x hx
  rw [eq,Nat.pow_one]
  exact Nat.le_refl _

theorem raw_cell {k N D C : Nat} {X : Matrix} {c : Int} (h : Crop k N D C X c) :
    rawCell k X c ≤ 8^(S k X c)*cellMoment X := by
  have local_bound (e : Cell) :
      W X c e ^ W X c e ≤ 8 ^ W X c e *
        mult (cells c e) (fun p => point X p ^ point X p) := by
    have t := entropy_with_zeros ((cells c e).map (point X))
    rw [List.length_map,cells_length,moment_map] at t
    exact t
  have grouped := mult_mono (xs:=edges k) (fun e _ => local_bound e)
  rw [mult_mul,mult_power,← mult_flatMap] at grouped
  rw [cell_full h.ok]
  apply Nat.le_trans grouped
  apply Nat.mul_le_mul_left
  apply mult_subset (visited_nd h.hc k) (square_nd N) (visited_sub h)
  exact fun p hp => Nat.pow_pos (h.full p hp).1

#print axioms raw_cell
end QueensFold
