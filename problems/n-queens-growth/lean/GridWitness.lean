import GridTheorem

/-!
# A positive lower test for the ordinary entropy cut

The 7 × 7 uniform grid has denominator 7 and all cell numerators 1.
For cutoff 6 and Euler parameter 254 it excludes the price 1301/10000.
This tests the variational quantity only, without invoking a solution
count or a probabilistic construction.
-/
namespace QueensGrid
open QueensGeometry QueensChain QueensPadding

private def square : Matrix :=
  (coordinates 7).flatMap fun i => (coordinates 7).map fun j => ((i,j),1)

private theorem inside_square : ∀ p ∈ square, AxisN 7 p.1.1 ∧ AxisN 7 p.1.2 := by
  intro p hp
  obtain ⟨i,hi,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  exact ⟨coord_mem.mp hi,coord_mem.mp hj⟩

private theorem line_check {f : Cell → Int} (hf : f = plusLine ∨ f = diag)
    (finite : ∀ d ∈ signedLabels 6, load square f (2*d) ≤ 7) :
    ∀ d, load square f (2*d) ≤ 7 := by
  intro d
  by_cases h : d ∈ signedLabels 6
  · exact finite d h
  rw [signed_mem] at h
  unfold load
  refine Nat.le_trans (Nat.le_of_eq (total_congr (g := fun _ => 0) ?_)) ?_
  · intro p hp
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := inside_square p hp
    apply if_neg
    rcases hf with rfl|rfl
    · unfold plusLine; omega
    · unfold diag; omega
  · rw [total_const,Nat.mul_zero]
    decide

private theorem square_ok : Admissible 7 7 square where
  nodup := by
    simp only [square,List.map_flatMap,List.map_map,Function.comp_def]
    refine List.pairwise_flatMap.mpr ⟨fun i _ =>
      List.pairwise_map.mpr ((coord_nd 7).imp (fun {_ _} ne h => ne (Prod.mk.inj h).2)),
      (coord_nd 7).imp ?_⟩
    intro i j ne x hx y hy h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    exact ne (Prod.mk.inj h).1
  inside := inside_square
  rows := by
    have h : ∀ i ∈ coordinates 7, load square Prod.fst i = 7 := by decide +kernel
    exact fun i hi => h i (coord_mem.mpr hi)
  columns := by
    have h : ∀ j ∈ coordinates 7, load square Prod.snd j = 7 := by decide +kernel
    exact fun j hj => h j (coord_mem.mpr hj)
  sum := line_check (.inl rfl) (by decide +kernel)
  diff := line_check (.inr rfl) (by decide +kernel)

theorem uniform_below : Below 13 100 := by
  refine ⟨by decide,by decide,1301,10000,by decide,by decide,by decide,?_⟩
  intro cover
  have bound := cover 7 (by decide) 7 (by decide) square square_ok 6
    (by decide) (by decide) 254 (by decide)
  exact (by decide +kernel : ¬massPower 7 6 7 * ((254^(254+1))^(3*7) * 10000^7)^7 ≤
    gridMoment 6 7 square * (((254+1)^(254+1))^(3*7) * (1301*7)^7)^7) bound

#print axioms uniform_below
end QueensGrid
