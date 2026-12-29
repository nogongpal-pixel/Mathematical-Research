import GridLines

/-! # Exact row and column loads and both diagonal capacity constraints -/

namespace QueensGrid
open QueensGeometry QueensOrient QueensPadding QueensChain QueensUpper
open QueensGrowth (orderNat)

variable {k : Nat} {c i d : Int} {f : Cell → Int}

theorem axial_load (hc : c=0 ∨ c=1) (hf : Axial f) (hi : AxisN (orderNat k c) i) :
    load (lifted k c) f i = 2*mass k c := by
  have axis := (axis_equiv hc).mp hi
  rw [lift_load hf.1]
  by_cases hz : i=0
  · subst i
    have e := (axis_zero_iff hc).mp axis
    rw [total_congr (fun _ hp => patch_axial_zero hc hf hp),total_const,if_pos ⟨e,rfl⟩]
    omega
  obtain ⟨j,hj,hpos⟩ : ∃ j ∈ indices k, i=2*j-c ∨ i= -(2*j-c) := by
    by_cases pos : 0 < i
    · obtain ⟨j,hj,up,e⟩ := axis_pos hc axis pos
      exact ⟨j,mem_indices.mpr ⟨hj,up⟩,.inl e⟩
    obtain ⟨j,hj,up,e⟩ := axis_pos hc (axis_neg axis) (by omega)
    exact ⟨j,mem_indices.mpr ⟨hj,up⟩,.inr (by omega)⟩
  rw [if_neg (fun h => hz h.2),Nat.add_zero,
    total_congr (fun _ hp => patch_axial hc hf hp hj hpos),total_mul]
  exact (congrArg (· * 2) (primary_total hc hj)).trans (Nat.mul_comm _ _)

private theorem real_zero (hc : c=0 ∨ c=1) (hd : d ∉ indices (2*k)) :
    realLoad k c d = 0 := by
  have h : ∀ p ∈ edges k, (if Label c p d then marginal k c (.inl p) else 0) = 0 := by
    intro p hp
    apply if_neg
    intro hl
    have h := mem_edges.mp hp
    unfold Valid at h
    unfold Label at hl
    exact hd (mem_indices.mpr (by omega))
  rw [realLoad,total_congr h,total_const,Nat.mul_zero]

theorem diagonal_load (hc : c=0 ∨ c=1) (hf : Diagonal f) (k : Nat) (d : Int) :
    load (lifted k c) f (2*d) =
      if d=0 then (if c=0 then 2*mass k c else 0) else 2*realLoad k c d.natAbs := by
  rw [lift_load hf.1,total_congr (fun _ hp => patch_diag hc hf hp d),total_mul]
  change realLoad k c d.natAbs * 2 + _ = _
  by_cases h : d=0
  · rw [real_zero hc (by rw [mem_indices]; omega)]
    simp [h]
  rw [if_neg (show ¬(c=0 ∧ 2*d=0) by omega),if_neg h,Nat.add_zero,Nat.mul_comm]

theorem diagonal_le (hc : c=0 ∨ c=1) (hf : Diagonal f) (k : Nat) (d : Int) :
    load (lifted k c) f (2*d) ≤ 2*mass k c := by
  rw [diagonal_load hc hf]
  by_cases h : d=0
  · rw [if_pos h]
    split <;> omega
  rw [if_neg h]
  by_cases hd : (d.natAbs : Int) ∈ indices (2*k)
  · exact Nat.mul_le_mul_left _ (real_load_le hc hd)
  rw [real_zero hc hd]
  omega

theorem lifted_admissible (hc : c=0 ∨ c=1) (k : Nat) :
    Admissible (orderNat k c) (2*(ordered k c).length) (lifted k c) where
  nodup := lifted_nodup hc k
  inside := fun _ h => lifted_inside hc h
  rows := fun _ hi => axial_load hc first_axial hi
  columns := fun _ hi => axial_load hc second_axial hi
  sum := diagonal_le hc sum_diagonal k
  diff := diagonal_le hc diff_diagonal k

#print axioms lifted_admissible
end QueensGrid
