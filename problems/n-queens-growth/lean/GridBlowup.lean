import GridInterpol
import GridBand

/-! Exact preservation of admissibility under subdivision. The same
linear interpolation formula holds for unused capacities. -/
namespace QueensGrid
open QueensGeometry QueensChain QueensPadding QueensUpper

variable {q D m a B : Nat} {X : Matrix} {f : Cell → Int}

theorem blowup_offset (hm : 0 < m) (d : Int) :
    ∃ (j : Int) (a : Nat), a < m ∧ d = (m:Int)*j+a := by
  have h : (0:Int) < m := by omega
  have lo := Int.emod_nonneg d (Int.ne_of_gt h)
  have up := Int.emod_lt_of_pos d h
  have eq := Int.emod_add_ediv d m
  exact ⟨d/(m:Int),(d%(m:Int)).toNat,by omega,by omega⟩

theorem blowup_slack (ok : Admissible q D X) (hf : f=plusLine ∨ f=diag)
    (j : Int) (ha : a<m) :
    remLine (m*D) (blowup m X) f ((m:Int)*j+a) =
      (m-a)*remLine D X f j + a*remLine D X f (j+1) := by
  have le : ∀ d, load X f (2*d) ≤ D := by
    rcases hf with rfl|rfl
    · exact ok.sum
    exact ok.diff
  unfold remLine
  rw [blowup_load ok hf j ha]
  have e : m*D = (m-a)*D + a*D := by
    rw [←Nat.add_mul,Nat.sub_add_cancel (Nat.le_of_lt ha)]
  have h := Nat.mul_le_mul_left (m-a) (le j)
  have g := Nat.mul_le_mul_left a (le (j+1))
  rw [Nat.mul_sub,Nat.mul_sub]
  omega

theorem blowup_line_bound {L : Nat} (ok : Admissible q D X)
    (hf : f=plusLine ∨ f=diag) (hm : 0<m)
    (le : ∀ j, load X f (2*j) ≤ L) (d : Int) :
    load (blowup m X) f (2*d) ≤ m*L := by
  obtain ⟨j,a,ha,rfl⟩ := blowup_offset hm d
  rw [blowup_load ok hf j ha]
  exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left (m-a) (le j))
    (Nat.mul_le_mul_left a (le (j+1))))
      (Nat.le_of_eq (by rw [← Nat.add_mul,Nat.sub_add_cancel (Nat.le_of_lt ha)]))

theorem blowup_ok (ok : Admissible q D X) (hm : 0 < m) :
    Admissible (m*q) (m*D) (blowup m X) where
  nodup := blowup_nd ok m
  inside := blowup_inside ok m
  rows := by
    intro x hx
    obtain ⟨i,u,hi,hu,rfl⟩ := block_repr hm hx
    exact blowup_rows ok hi hu
  columns := by
    intro y hy
    obtain ⟨j,v,hj,hv,rfl⟩ := block_repr hm hy
    exact blowup_columns ok hj hv
  sum := blowup_line_bound ok (.inl rfl) hm ok.sum
  diff := blowup_line_bound ok (.inr rfl) hm ok.diff

theorem blowup_full (hm : 0 < m)
    (full : ∀ i j, AxisN q i → AxisN q j → ∃ w, ((i,j),w)∈X ∧ 0<w ∧ w≤B) :
    ∀ i j, AxisN (m*q) i → AxisN (m*q) j →
      ∃ w, ((i,j),w)∈blowup m X ∧ 0<w ∧ w≤B := by
  intro i j hi hj
  obtain ⟨s,x,hs,hx,rfl⟩ := block_repr hm hi
  obtain ⟨t,y,ht,hy,rfl⟩ := block_repr hm hj
  obtain ⟨w,hw,lo,up⟩ := full s t hs ht
  refine ⟨w,?_,lo,up⟩
  exact List.mem_flatMap.mpr ⟨_,hw,List.mem_flatMap.mpr
    ⟨x,coord_mem.mpr hx,List.mem_map.mpr ⟨y,coord_mem.mpr hy,rfl⟩⟩⟩

theorem blowup_cell (m : Nat) (X : Matrix) :
    cellMoment (blowup m X) = cellMoment X ^ (m^2) := by
  have len : (coordinates m).length = m := by simp [coordinates]
  simp only [cellMoment,moment_map,blowup,mult_flatMap,mult_map,mult_const,len,
    Nat.pow_two,Nat.pow_mul]
  rw [power_product,power_product]

#print axioms blowup_ok
#print axioms blowup_cell
#print axioms blowup_slack
end QueensGrid
