import FoldLines
import GridRefine

/-! Choose a subdivision factor divisible by four just large enough
for the shifted square. Strict integer bounds on coarse diagonals
become a uniform slack after subdivision. -/
namespace QueensFold
open QueensGrid QueensGeometry QueensOrient

variable {q C b x y : Nat} {Y : Matrix} {c : Int}

theorem seed_size (hq : 0<q) (k : Nat) :
    ∃ m, 0<m ∧ 4*k+2 ≤ m*q ∧ m*q ≤ 4*k+4*q ∧ m*q = 2*(m*q/2) := by
  have a := Nat.mod_add_div k q
  have l := Nat.mod_lt k hq
  refine ⟨4*(k/q+1), Nat.mul_pos (by decide) (Nat.succ_pos _),?_⟩
  rw [Nat.mul_assoc,Nat.succ_mul (k/q) q,Nat.mul_comm (k/q) q]
  omega

theorem seed_diag (ok : Admissible q C Y)
    (strict : ∀ f, f=plusLine ∨ f=diag → ∀ j, load Y f (2*j) < C)
    {m : Nat} (hm : 0<m) (c d : Int) :
    diagSum (blowup m Y) c d ≤ 4*(m*(C-1)) := by
  have bound (f : Cell → Int) (hf : f=plusLine ∨ f=diag) :
      ∀ j, load (blowup m Y) f (2*j) ≤ m*(C-1) :=
    blowup_line_bound ok hf hm (fun j => by have := strict f hf j; omega)
  have dif := bound diag (.inr rfl)
  have add := bound plusLine (.inl rfl)
  unfold diagSum
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add (dif _) (dif _))
    (Nat.add_le_add (add _) (add _))) (by omega)

theorem seed_crop_diag (hq : 0<q) (ok : Admissible q C Y) (h : RichGrid q C Y x y b)
    (full : ∀ i j, AxisN q i → AxisN q j → ∃ w, ((i,j),w)∈Y ∧ 0<w ∧ w≤C)
    (strict : ∀ f, f=plusLine ∨ f=diag → ∀ j, load Y f (2*j) < C)
    (k : Nat) (hc : c=0 ∨ c=1) :
    ∃ m, 0<m ∧ m*q ≤ 4*k+4*q ∧ Crop k (m*q) (m*C) C (blowup m Y) c ∧
      RichGrid (m*q) (m*C) (blowup m Y) x y b ∧
      ∀ d, diagSum (blowup m Y) c d ≤ 4*(m*(C-1)) := by
  obtain ⟨m,hm,size,top,even⟩ := seed_size hq k
  have good := blowup_ok ok hm
  refine ⟨m,hm,top,⟨hc,size,even,good,?_⟩,refine_rich hq hm ok h,seed_diag ok strict hm c⟩
  intro p hp
  obtain ⟨hi,hj⟩ := square_mem.mp hp
  obtain ⟨w,hw,lo,up⟩ := blowup_full hm full _ _ hi hj
  rw [point_of_mem good hw]
  exact ⟨lo,up⟩

theorem seed_crop (hq : 0<q) (ok : Admissible q C Y) (h : RichGrid q C Y x y b)
    (full : ∀ i j, AxisN q i → AxisN q j → ∃ w, ((i,j),w)∈Y ∧ 0<w ∧ w≤C)
    (strict : ∀ f, f=plusLine ∨ f=diag → ∀ j, load Y f (2*j) < C)
    (k : Nat) (hc : c=0 ∨ c=1) :
    ∃ m, 0<m ∧ m*q ≤ 4*k+4*q ∧ Crop k (m*q) (m*C) C (blowup m Y) c ∧
      RichGrid (m*q) (m*C) (blowup m Y) x y b ∧
      ∀ d ∈ indices (2*k), use k (blowup m Y) c d ≤ 4*(m*(C-1)) := by
  obtain ⟨m,hm,top,crop,rich,diag⟩ := seed_crop_diag hq ok h full strict k hc
  exact ⟨m,hm,top,crop,rich,fun d hd => Nat.le_trans (use_le crop hd) (diag d)⟩

#print axioms seed_crop
end QueensFold
