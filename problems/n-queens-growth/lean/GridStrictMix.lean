import GridSeed
import GridRefine
import GridMix

/-! A three-fold refinement makes the seed and the given grid
commensurable. Adding any positive multiple of the seed gives strict
entry and diagonal bounds. -/
namespace QueensGrid
open QueensGeometry

variable {q D F a d B : Nat} {X Y : Matrix}

theorem mix_full_pos (ok : Admissible q D X) (seed : Admissible q F Y)
    (full : ∀ i j, AxisN q i → AxisN q j → ∃ w, ((i,j),w)∈Y ∧ 0<w ∧ w≤B)
    (hd : 0<d) (a : Nat) :
    ∀ i j, AxisN q i → AxisN q j →
      ∃ w, ((i,j),w)∈mix q a d X Y ∧ 0<w ∧ w≤a*D+d*F := by
  intro i j hi hj
  obtain ⟨w,hw,pos,_⟩ := full i j hi hj
  have mem : (i,j) ∈ squareCells q := square_mem.mpr ⟨hi,hj⟩
  refine ⟨point (mix q a d X Y) (i,j),?_,?_,point_le (mix_ok ok seed a d) (i,j)⟩
  · exact mem_fullGrid.mpr ⟨mem,mix_point ok seed a d mem⟩
  rw [mix_point ok seed a d mem,point_of_mem seed hw]
  exact Nat.lt_of_lt_of_le (Nat.mul_pos hd pos) (Nat.le_add_left _ _)

theorem mix_strict_lines (ok : Admissible q D X) (seed : Admissible q F Y)
    (low : ∀ f, f=plusLine ∨ f=diag → ∀ j, load Y f (2*j)<F)
    (hd : 0<d) (a : Nat) :
    ∀ f, f=plusLine ∨ f=diag → ∀ j, load (mix q a d X Y) f (2*j)<a*D+d*F := by
  intro f hf j
  have pos : 0 < remLine F Y f j := Nat.sub_pos_of_lt (low f hf j)
  exact Nat.lt_of_sub_pos (show 0 < remLine (a*D+d*F) (mix q a d X Y) f j by
    rw [mix_rem ok seed a d hf j]
    exact Nat.lt_of_lt_of_le (Nat.mul_pos hd pos) (Nat.le_add_left _ _))

end QueensGrid
