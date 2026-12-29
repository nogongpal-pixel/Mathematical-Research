import GridStrict

/-! A positive seed on the same side as the three-fold refinement
of an arbitrary coarse grid. -/
namespace QueensGrid
open QueensGeometry

theorem strict_seed {n : Nat} (hn : 0<n) :
    Admissible (3*n) (n*10) (blowup n strict3) ∧
    (∀ i j, AxisN (3*n) i → AxisN (3*n) j →
      ∃ w, ((i,j),w) ∈ blowup n strict3 ∧ 0<w ∧ w≤4) ∧
    ∀ f, f=plusLine ∨ f=diag → ∀ j, load (blowup n strict3) f (2*j) < n*10 := by
  rw [Nat.mul_comm 3 n]
  exact ⟨blowup_ok strict3_ok hn,blowup_full hn strict3_full,
    fun f hf j => Nat.lt_of_le_of_lt (blowup_line_bound strict3_ok hf hn (strict3_lines hf) j)
      (Nat.mul_lt_mul_of_pos_left (by decide) hn)⟩

#print axioms strict_seed
end QueensGrid
