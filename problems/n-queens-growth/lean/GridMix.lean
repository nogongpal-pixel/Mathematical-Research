import GridPoints

/-!
# Mixtures of admissible grids

The two boards may have different supports and denominators. Filling all
zero entries lets us add the weighted numerators point by point. Both
the line loads and the slack numerators are linear under this operation.
-/
namespace QueensGrid
open QueensGeometry QueensChain QueensPadding

def mix (n a b : Nat) (X Y : Matrix) :=
  fullGrid n (fun p => a*point X p + b*point Y p)

variable {n D F : Nat} {X Y : Matrix} {p : Cell} {f : Cell → Int}
  (hX : Admissible n D X) (hY : Admissible n F Y)

include hX hY

theorem mix_load (a b : Nat) (f : Cell → Int) (d : Int) :
    load (mix n a b X Y) f d = a*load X f d + b*load Y f d := by
  rw [Nat.mul_comm a,Nat.mul_comm b,← full_load hX,← full_load hY,
    ← total_mul,← total_mul,← total_add,load,mix,fullGrid,total_map]
  apply total_congr
  intro p _
  by_cases eq : f p = d <;> simp [eq,Nat.mul_comm]

theorem mix_ok (a b : Nat) : Admissible n (a*D+b*F) (mix n a b X Y) := by
  refine ⟨fullGrid_nd _ _,?_,?_,?_,?_,?_⟩
  · rintro ⟨p,u⟩ h
    exact square_mem.mp (mem_fullGrid.mp h).1
  · intro i hi
    rw [mix_load hX hY,hX.rows i hi,hY.rows i hi]
  · intro j hj
    rw [mix_load hX hY,hX.columns j hj,hY.columns j hj]
  · intro d
    rw [mix_load hX hY]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (hX.sum d)) (Nat.mul_le_mul_left _ (hY.sum d))
  · intro d
    rw [mix_load hX hY]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (hX.diff d)) (Nat.mul_le_mul_left _ (hY.diff d))

theorem mix_point (a b : Nat) (hp : p ∈ squareCells n) :
    point (mix n a b X Y) p = a*point X p + b*point Y p :=
  point_of_mem (mix_ok hX hY a b) (mem_fullGrid.mpr ⟨hp,rfl⟩)

theorem mix_rem (a b : Nat) (hf : f=plusLine ∨ f=diag) (d : Int) :
    remLine (a*D+b*F) (mix n a b X Y) f d =
      a*remLine D X f d + b*remLine F Y f d := by
  have le : load X f (2*d) ≤ D ∧ load Y f (2*d) ≤ F := by
    rcases hf with rfl|rfl
    · exact ⟨hX.sum d,hY.sum d⟩
    exact ⟨hX.diff d,hY.diff d⟩
  have l := Nat.mul_le_mul_left a le.1
  have r := Nat.mul_le_mul_left b le.2
  unfold remLine
  rw [mix_load hX hY,Nat.mul_sub,Nat.mul_sub]
  omega

#print axioms mix_ok
#print axioms mix_rem
end QueensGrid
