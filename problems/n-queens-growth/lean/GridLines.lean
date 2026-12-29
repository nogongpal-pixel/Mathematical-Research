import GridEntries

/-! # Line sums on the reflected cells -/

namespace QueensGrid
open QueensGeometry QueensOrient QueensPadding QueensChain QueensUpper QueensAMGM

abbrev Projection (f : Cell → Int) (c : Int) (p : Edge) (x y : Int) : Prop :=
  ((positions c p).map f).Perm (doubled x y)

def Axial (f : Cell → Int) : Prop :=
  f (0,0) = 0 ∧ ∀ c p, Projection f c p (2*p.1-c) (2*p.2-c)

def Diagonal (f : Cell → Int) : Prop :=
  f (0,0) = 0 ∧ ∀ c p, Projection f c p (2*(p.2-p.1)) (2*(p.1+p.2-c))

theorem first_axial : Axial Prod.fst := ⟨rfl,fun _ _ => oct_rows _ _⟩
theorem second_axial : Axial Prod.snd := ⟨rfl,fun _ _ => oct_cols _ _⟩

theorem sum_diagonal : Diagonal plusLine := by
  refine ⟨rfl,?_⟩
  intro c p
  rw [show 2*(p.2-p.1) = (2*p.2-c)-(2*p.1-c) by omega,
    show 2*(p.1+p.2-c) = (2*p.1-c)+(2*p.2-c) by omega]
  exact oct_sums _ _

theorem diff_diagonal : Diagonal diag := by
  refine ⟨rfl,?_⟩
  intro c p
  rw [show 2*(p.2-p.1) = (2*p.2-c)-(2*p.1-c) by omega,
    show 2*(p.1+p.2-c) = (2*p.1-c)+(2*p.2-c) by omega]
  exact oct_diffs _ _

variable {k : Nat} {c x y i : Int} {p : Edge} {f : Cell → Int}

private theorem double_sum (hx : 0 < x) (hy : x < y) (w : Nat) (i : Int) :
    total (doubled x y) (fun j => if j=i then w else 0) =
      (if i=x ∨ i= -x ∨ i=y ∨ i= -y then w else 0) * 2 := by
  simp only [doubled,total_cons,total_nil]
  by_cases a : i=x
  · simp [a,show -x ≠ x by omega,show y ≠ x by omega,show -y ≠ x by omega,Nat.mul_two]
  by_cases b : i= -x
  · simp [b,show x ≠ -x by omega,show y ≠ -x by omega,show -y ≠ -x by omega,Nat.mul_two]
  by_cases d : i=y
  · simp [d,show x ≠ y by omega,show -x ≠ y by omega,show -y ≠ y by omega,Nat.mul_two]
  by_cases e : i= -y
  · simp [e,show x ≠ -y by omega,show -x ≠ -y by omega,show y ≠ -y by omega,Nat.mul_two]
  simp [a,b,d,e,Ne.symm a,Ne.symm b,Ne.symm d,Ne.symm e]

private theorem patch_load (proj : Projection f c p x y) (hx : 0 < x) (hy : x < y)
    (k : Nat) (i : Int) :
    load (patch k c p) f i =
      (if i=x ∨ i= -x ∨ i=y ∨ i= -y then marginal k c (.inl p) else 0) * 2 := by
  rw [← double_sum hx hy,load,patch,total_map]
  have e := sum_perm (proj.map (fun j => if j=i then marginal k c (.inl p) else 0))
  rw [List.map_map] at e
  exact e

theorem patch_axial (hc : c=0 ∨ c=1) (hf : Axial f) (hp : p ∈ edges k)
    {j : Int} (hj : j ∈ indices k) (hi : i=2*j-c ∨ i= -(2*j-c)) :
    load (patch k c p) f i = (if Primary p j then marginal k c (.inl p) else 0) * 2 := by
  obtain ⟨u,v⟩ := positive_edge hc hp
  have h := mem_indices.mp hj
  rw [patch_load (hf.2 c p) u v]
  split <;> split <;> first | rfl | unfold Primary at *; omega

theorem patch_diag (hc : c=0 ∨ c=1) (hf : Diagonal f) (hp : p ∈ edges k) (d : Int) :
    load (patch k c p) f (2*d) =
      (if Label c p (d.natAbs : Int) then marginal k c (.inl p) else 0) * 2 := by
  obtain ⟨u,v⟩ := positive_edge hc hp
  rw [patch_load (hf.2 c p) (by omega) (by omega)]
  split <;> split <;> first | rfl | unfold Label at *; omega

theorem lift_load (hf : f (0,0) = 0) (k : Nat) (c i : Int) :
    load (lifted k c) f i = total (edges k) (fun p => load (patch k c p) f i) +
      (if c=0 ∧ i=0 then 2*mass k c else 0) := by
  rw [lifted,load,total_append,rings,total_flatMap]
  congr 1
  by_cases h : c=0
  · simp [middle,h,hf,eq_comm]
  simp [middle,h]

theorem patch_axial_zero (hc : c=0 ∨ c=1) (hf : Axial f) (hp : p ∈ edges k) :
    load (patch k c p) f 0 = 0 := by
  obtain ⟨u,v⟩ := positive_edge hc hp
  rw [patch_load (hf.2 c p) u v, if_neg (by omega), Nat.zero_mul]

end QueensGrid
