import FoldBase

/-!
# Incidence with the four lines associated to a folded coordinate

Of the four signed projections at a positive index exactly one contains
a given cell of an incident edge. None contain a cell of any other edge.
The same statement applies to diagonal lines after a linear change of
coordinates.
-/
namespace QueensFold
open QueensGrid QueensGeometry QueensOrient QueensChain QueensPadding
open QueensGreedy (primaryScore labelScore)

def axialHit (c j : Int) (w : Cell → Nat) (p : Cell) : Nat :=
  ((if p.1=2*j-c+(1-c) then w p else 0) + (if p.1= -(2*j-c)+(1-c) then w p else 0)) +
  ((if p.2=2*j-c+(1-c) then w p else 0) + (if p.2= -(2*j-c)+(1-c) then w p else 0))

def diagHit (c d : Int) (w : Cell → Nat) (p : Cell) : Nat :=
  ((if diag p = 2*d then w p else 0) + (if diag p = 2*(-d) then w p else 0)) +
  ((if plusLine p = 2*(d+(1-c)) then w p else 0) +
   (if plusLine p = 2*(-d+(1-c)) then w p else 0))

private theorem two_signs (a z : Int) (hz : 0 < z) (w : Nat) :
    (if a=z then w else 0) + (if a= -z then w else 0) =
      if (a.natAbs:Int)=z then w else 0 := by
  split <;> split <;> split <;> omega

private theorem pick_one {x y : Int} {p : Cell} (hx : 0 < x) (hy : x < y)
    (hp : p ∈ oct x y) {z : Int} (hz : 0 < z) (w : Nat) :
    ((if p.1=z then w else 0) + (if p.1= -z then w else 0)) +
    ((if p.2=z then w else 0) + (if p.2= -z then w else 0)) =
    (if z=x ∨ z=y then w else 0) := by
  have h := oct_signature hx hy hp
  rw [two_signs _ _ hz,two_signs _ _ hz]
  split <;> split <;> split <;> omega

private theorem diagonal_oct {x y : Int} {p : Cell} (hp : p ∈ oct x y) :
    (diag p,plusLine p) ∈ oct (y-x) (x+y) := by
  simp only [oct,List.mem_cons,List.not_mem_nil,or_false] at hp ⊢
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · right; right; left; apply Prod.ext <;> simp only [diag,plusLine] <;> omega
  · right; right; right; right; right; left; apply Prod.ext <;> simp only [diag,plusLine] <;> omega
  · right; right; right; right; right; right; left; apply Prod.ext <;> simp only [diag,plusLine] <;> omega
  · right; left; apply Prod.ext <;> simp only [diag,plusLine] <;> omega
  · left; apply Prod.ext <;> simp only [diag,plusLine] <;> omega
  · right; right; right; right; left; apply Prod.ext <;> simp only [diag,plusLine] <;> omega
  · right; right; right; right; right; right; right; apply Prod.ext <;> simp only [diag,plusLine] <;> omega
  · right; right; right; left; apply Prod.ext <;> simp only [diag,plusLine] <;> omega

variable {k : Nat} {c j d : Int} {e p : Cell}

theorem axialHit_cell (hc : c=0 ∨ c=1) (hj : j ∈ indices k) (he : e ∈ edges k)
    (hp : p ∈ cells c e) (w : Cell → Nat) :
    axialHit c j w p = (if Primary e j then w p else 0) := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  obtain ⟨lo,hi⟩ := positive_edge hc he
  have pos := mem_indices.mp hj
  have h := pick_one lo hi hq (z:=2*j-c) (by omega) (w (shift c q))
  have eq : (2*j-c = 2*e.1-c ∨ 2*j-c = 2*e.2-c) ↔ Primary e j := by
    unfold Primary; omega
  simp only [eq] at h
  simpa only [axialHit,shift,Int.add_left_inj] using h

theorem diagHit_cell (hc : c=0 ∨ c=1) (hd : d ∈ indices (2*k)) (he : e ∈ edges k)
    (hp : p ∈ cells c e) (w : Cell → Nat) :
    diagHit c d w p = (if Label c e d then w p else 0) := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  obtain ⟨lo,hi⟩ := positive_edge hc he
  have pos := mem_indices.mp hd
  have h := pick_one (hp:=diagonal_oct hq) (by omega) (by omega)
    (z:=2*d) (by omega) (w (shift c q))
  have eq : (2*d = (2*e.2-c)-(2*e.1-c) ∨ 2*d = (2*e.1-c)+(2*e.2-c)) ↔
      Label c e d := by unfold Label; omega
  simp only [eq] at h
  simp only [diagHit,show diag (shift c q) = diag q by unfold shift diag; simp only; omega,
    show plusLine (shift c q) = 2*(d+(1-c)) ↔ plusLine q = 2*d by
      unfold shift plusLine; simp only; omega,
    show plusLine (shift c q) = 2*(-d+(1-c)) ↔ plusLine q = -(2*d) by
      unfold shift plusLine; simp only; omega,
    show 2*(-d) = -(2*d) by omega]
  exact h

theorem axial_visited (hc : c=0 ∨ c=1) (hj : j ∈ indices k) (w : Cell → Nat) :
    total (visited k c) (axialHit c j w) =
    primaryScore (edges k) (fun e => total (cells c e) w) j := by
  rw [visited,total_flatMap,primaryScore]
  apply total_congr
  intro e he
  rw [total_congr (fun p hp => axialHit_cell hc hj he hp w)]
  by_cases h : Primary e j
  · simp only [if_pos h]
  simp only [if_neg h,total_const,Nat.mul_zero]

theorem diag_visited (hc : c=0 ∨ c=1) (hd : d ∈ indices (2*k)) (X : Matrix) :
    total (visited k c) (diagHit c d (point X)) = use k X c d := by
  rw [visited,total_flatMap,use,labelScore]
  apply total_congr
  intro e he
  rw [total_congr (fun p hp => diagHit_cell hc hd he hp (point X))]
  by_cases h : Label c e d
  · simp only [if_pos h,W]
  simp only [if_neg h,total_const,Nat.mul_zero]

theorem axial_complement {xs : List Cell} {w : Cell → Nat} {C : Nat}
    (bound : ∀ p ∈ xs, w p ≤ C) (c j : Int) :
    total xs (axialHit c j w) + total xs (axialHit c j (fun p => C-w p)) =
    total xs (axialHit c j (fun _ => C)) := by
  rw [← total_add]
  apply total_congr
  intro p hp
  have le := bound p hp
  have eq (s : Int) (t : Int) :
      (if s=t then w p else 0) + (if s=t then C-w p else 0) =
      (if s=t then C else 0) := by split <;> omega
  unfold axialHit
  rw [Nat.add_add_add_comm]
  congr 1 <;> rw [Nat.add_add_add_comm,eq,eq]

#print axioms axial_visited
#print axioms diag_visited
end QueensFold
