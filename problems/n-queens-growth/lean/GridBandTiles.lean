import GridBand

/-!
# Tiling the diagonal offsets and shifting a slack product

Each offset on a refined band has exactly one Euclidean quotient and
remainder. Moving the band by one step exchanges its two empty endpoints.
-/
namespace QueensGrid
open QueensGeometry QueensChain QueensUpper QueensAMGM

private theorem tile_div {m a : Nat} (ha : a < m) (j : Int) :
    ((m:Int)*j+a)/(m:Int) = j := by
  have pos : (0:Int) < m := by omega
  have lo : j ≤ ((m:Int)*j+a)/(m:Int) := (Int.le_ediv_iff_mul_le pos).mpr
    (by rw [Int.mul_comm]; omega)
  have hi : ((m:Int)*j+a)/(m:Int) < j+1 := (Int.ediv_lt_iff_lt_mul pos).mpr
    (by rw [Int.add_mul,Int.one_mul,Int.mul_comm j]; omega)
  omega

theorem tile_perm (n m : Nat) (hm : 0 < m) :
    (band (m*n)).Perm ((band n).flatMap (fun j =>
      (List.range m).map (fun a : Nat => (m:Int)*j+a))) := by
  apply band_perm (band_nd _)
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro j _
      apply List.pairwise_map.mpr
      exact List.nodup_range.imp (fun {_ _} ne h => ne (by omega))
    apply (band_nd n).imp
    intro i j ne x hx y hy h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    apply ne
    rw [← tile_div (List.mem_range.mp ha) i,h,tile_div (List.mem_range.mp hb)]
  intro x
  rw [band_mem,Int.ofNat_mul,List.mem_flatMap]
  have pos : (0:Int) < m := by omega
  constructor
  · intro h
    have low := Int.emod_nonneg x (Int.ne_of_gt pos)
    have high := Int.emod_lt_of_pos x pos
    refine ⟨x/m,band_mem.mpr ⟨?_,?_⟩,List.mem_map.mpr
      ⟨(x%m).toNat,List.mem_range.mpr (by omega),?_⟩⟩
    · rw [Int.le_ediv_iff_mul_le pos,Int.neg_mul,Int.mul_comm]; exact h.1
    · rw [Int.ediv_lt_iff_lt_mul pos,Int.mul_comm]; exact h.2
    · have eq := Int.emod_add_ediv x (m:Int)
      omega
  rintro ⟨j,hj,hx⟩
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  have aup := List.mem_range.mp ha
  obtain ⟨lo,up⟩ := band_mem.mp hj
  have low := Int.mul_le_mul_of_nonneg_left lo (Int.le_of_lt pos)
  have high := Int.mul_le_mul_of_nonneg_left (show j+1 ≤ (n:Int) by omega) (Int.le_of_lt pos)
  rw [Int.mul_neg] at low
  rw [Int.mul_add,Int.mul_one] at high
  omega

theorem shift_mult {n D : Nat} {X : Matrix} {f : Cell → Int}
    (hn : 0 < n) (ok : Admissible n D X) (hf : f=plusLine ∨ f=diag) (g : Nat → Nat) :
    mult (band n) (fun j => g (remLine D X f (j+1))) =
    mult (band n) (fun j => g (remLine D X f j)) := by
  have shift : ((band n).map (fun j => j+1)).Perm ((n:Int)::signedLabels (n-1)) := by
    apply band_perm
    · exact List.pairwise_map.mpr ((band_nd n).imp (fun {_ _} ne e => ne (by omega)))
    · exact List.nodup_cons.mpr ⟨by rw [signed_mem]; omega,signed_nd _⟩
    intro x
    rw [List.mem_map,List.mem_cons,signed_mem]
    constructor
    · rintro ⟨j,hj,rfl⟩
      rw [band_mem] at hj
      omega
    intro h
    exact ⟨x-1,band_mem.mpr (by omega),by omega⟩
  have lhs := prod_perm (shift.map (fun j => g (remLine D X f j)))
  have rhs := prod_perm ((band_bot hn).map (fun j => g (remLine D X f j)))
  rw [List.map_cons,prod_cons,empty_offset ok hf (Or.inr (Int.le_refl _))] at lhs
  rw [List.map_cons,prod_cons,empty_offset ok hf (Or.inl (Int.le_refl _))] at rhs
  rw [List.map_map] at lhs
  exact lhs.trans rhs.symm

#print axioms tile_perm
#print axioms shift_mult
end QueensGrid
