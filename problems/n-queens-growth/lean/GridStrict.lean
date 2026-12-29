import GridBlowup

/-!
# A strictly positive seed with spare capacity on every diagonal

The 3 × 3 seed has denominator 10. Subdividing preserves its entry
bounds and scales each diagonal capacity bound by the subdivision
factor, giving strict grids of any order divisible by three.
-/
namespace QueensGrid
open QueensGeometry QueensChain QueensPadding

def strict3 : Matrix :=
  [((-2,-2),3),((-2,0),4),((-2,2),3),
   (( 0,-2),4),(( 0,0),2),(( 0,2),4),
   (( 2,-2),3),(( 2,0),4),(( 2,2),3)]

theorem strict3_inside : ∀ p ∈ strict3, AxisN 3 p.1.1 ∧ AxisN 3 p.1.2 := by
  simp only [←coord_mem]
  decide +kernel

theorem strict3_full : ∀ i j, AxisN 3 i → AxisN 3 j →
    ∃ w, ((i,j),w)∈strict3 ∧ 0<w ∧ w≤4 := by
  have finite : ∀ i ∈ coordinates 3, ∀ j ∈ coordinates 3,
      ∃ w ∈ List.range 5, ((i,j),w)∈strict3 ∧ 0<w ∧ w≤4 := by decide +kernel
  intro i j hi hj
  obtain ⟨w,_,h⟩ := finite i (coord_mem.mpr hi) j (coord_mem.mpr hj)
  exact ⟨w,h⟩

theorem strict3_lines {f : Cell → Int} (hf : f=plusLine ∨ f=diag) :
    ∀ j, load strict3 f (2*j) ≤ 8 := by
  have finite : ∀ j ∈ signedLabels 2, load strict3 f (2*j) ≤ 8 := by
    rcases hf with rfl|rfl <;> decide +kernel
  intro j
  by_cases hj : j ∈ signedLabels 2
  · exact finite j hj
  rw [signed_mem] at hj
  unfold load
  refine Nat.le_trans (Nat.le_of_eq (total_congr (g := fun _ => 0) ?_)) ?_
  · intro p hp
    obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := strict3_inside p hp
    apply if_neg
    rcases hf with rfl|rfl
    · unfold plusLine; omega
    unfold diag; omega
  rw [total_const,Nat.mul_zero]
  decide

theorem strict3_ok : Admissible 3 10 strict3 where
  nodup := by decide +kernel
  inside := strict3_inside
  rows := by
    have h : ∀ i ∈ coordinates 3, load strict3 Prod.fst i = 10 := by decide +kernel
    exact fun i hi => h i (coord_mem.mpr hi)
  columns := by
    have h : ∀ j ∈ coordinates 3, load strict3 Prod.snd j = 10 := by decide +kernel
    exact fun j hj => h j (coord_mem.mpr hj)
  sum := fun j => Nat.le_trans (strict3_lines (.inl rfl) j) (by decide)
  diff := fun j => Nat.le_trans (strict3_lines (.inr rfl) j) (by decide)

#print axioms strict3_ok
#print axioms strict3_full
end QueensGrid
