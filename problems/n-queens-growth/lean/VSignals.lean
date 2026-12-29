import VScale
import VFacts

/-! Signed integer observations frozen immediately before the first
edge covering their vertex. The list contains both types of vertex
and no dependence on a random law. -/
namespace QueensV
open QueensGeometry QueensGreedy QueensOrient QueensSwitch QueensChain QueensWalk
open QueensCompletion (Pack)
open QueensTrack (Path Signal le_peak)

def population (k : Nat) : List V :=
  (indices k).map (fun j => (false,j)) ++ (indices (2*k)).map (fun j => (true,j))

def beforeHit (c : Int) (v : V) (p : Path) : Path :=
  p.takeWhile fun e => decide (v ∉ verts c e)

variable {k M E : Nat} {c j : Int} {p : Path} {e : Cell} {v : V} {f : Density k}

def frozen (f : Density k) (c : Int) (M : Nat) (v : V) (p : Path) : Int :=
  (X f c M (beforeHit c v p) v : Int) - (M/f.D * level f c v : Nat)

def signals (f : Density k) (c : Int) (M : Nat) : List Signal :=
  (population k).map (frozen f c M)

theorem primary_population : (false,j) ∈ population k ↔ j ∈ indices k := by
  simp [population]

theorem label_population : (true,j) ∈ population k ↔ j ∈ indices (2*k) := by
  simp [population]

theorem signal_count (f : Density k) (c : Int) (M : Nat) :
    (signals f c M).length ≤ (2*k+1)^3 := by
  rw [signals,List.length_map,population,List.length_append,List.length_map,List.length_map,
      indices_length,indices_length]
  have h : 1 ≤ (2*k+1)^3 := Nat.pow_pos (by omega)
  have m : 2*k+1 ≤ (2*k+1)^2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  rw [Nat.pow_succ (2*k+1) 2,Nat.mul_succ]
  have big : 4*k ≤ (2*k+1)^2*(2*k) := Nat.le_trans
    (show 4*k ≤ (2*k+1)*(2*k) by
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 2]
      have : k ≤ k*(2*k) := by
        cases k with
        | zero => simp
        | succ n => exact Nat.le_mul_of_pos_right _ (by omega)
      omega)
    (Nat.mul_le_mul_right _ m)
  omega

theorem edge_population (hc : c=0 ∨ c=1) (he : e ∈ edges k) (hv : v ∈ verts c e) :
    v ∈ population k := by
  rcases v with ⟨b,j⟩
  cases b with
  | false =>
    have valid := (mem_edges.mp he).1
    have hj := primary_iff.mp hv
    apply primary_population.mpr
    apply mem_indices.mpr
    unfold Primary at hj
    unfold Valid at valid
    omega
  | true =>
    exact label_population.mpr
      (labels_sub hc he j ((labels_iff he).mpr ((label_iff he).mp hv)))

theorem move_live (pack : Pack k c p) (oriented : ∀ e ∈ p, e.1 < e.2)
    (hm : e ∈ moves k c p) (hv : v ∈ verts c e) : live c p v := by
  intro x hx hvx
  have hx' := mem_edges.mpr ⟨pack.bounds x hx,oriented x hx⟩
  exact (apart_iff hx' (moves_edge hm)).mp ((mem_boardMoves.mp hm).2.2 x hx) v hvx hv

theorem before_live (h : live c p v) : beforeHit c v p = p := by
  have t := List.takeWhile_append_of_pos (l₁:=p) (l₂:=[]) (p:=fun e => decide (v ∉ verts c e))
    (fun e he => decide_eq_true (h e he))
  simpa only [List.append_nil,List.takeWhile_nil] using t

theorem before_fixed (h : ¬live c p v) (e : Cell) :
    beforeHit c v (p ++ [e]) = beforeHit c v p := by
  unfold beforeHit
  induction p with
  | nil => exact False.elim (h (by simp [live]))
  | cons x xs ih =>
    by_cases cover : v ∈ verts c x
    · simp [List.takeWhile_cons,cover]
    · have tail : ¬live c xs v := by
        intro q
        apply h
        exact List.forall_mem_cons.mpr ⟨cover,q⟩
      simpa [List.takeWhile_cons,cover] using ih tail

theorem frozen_live (f : Density k) (M : Nat) (h : live c p v) :
    frozen f c M v p = (X f c M p v : Int) - (M/f.D * level f c v : Nat) := by
  rw [frozen,before_live h]

theorem change_live (f : Density k) (M : Nat) (h : live c p v) (e : Cell) :
    moveChange (frozen f c M v) p e =
      (nextX f c M p v e : Int) - (X f c M p v : Int) := by
  have eq : X f c M (beforeHit c v (p ++ [e])) v = nextX f c M p v e := by
    unfold beforeHit nextX
    rw [List.takeWhile_append_of_pos (fun x hx => decide_eq_true (h x hx))]
    by_cases hx : v ∈ verts c e <;> simp [List.takeWhile_cons,hx]
  rw [moveChange,frozen_live f M h,frozen,eq]
  omega

theorem change_fixed (f : Density k) (M : Nat) (h : ¬live c p v) (e : Cell) :
    moveChange (frozen f c M v) p e = 0 := by
  rw [moveChange,frozen,frozen,before_fixed h,Int.sub_self]

theorem frozen_bound (f : Density k) (M : Nat) (hv : v ∈ population k) (hl : live c p v) :
    ((X f c M p v : Int) - (M/f.D * level f c v : Nat)).natAbs ≤ maxError (signals f c M) p := by
  rw [← frozen_live f M hl]
  exact le_peak (fun (g : Signal) => (g p).natAbs) (List.mem_map_of_mem hv)

theorem close_live (cl : Clear f c M) (hv : v ∈ population k) (hl : live c p v) :
    Close (X f c M p v * f.D) (M * level f c v) (maxError (signals f c M) p * f.D) := by
  have h := frozen_bound f M hv hl
  let u := M/f.D * level f c v
  let d := maxError (signals f c M) p
  have lo : X f c M p v ≤ u + d := by unfold u d; omega
  have hi : u ≤ X f c M p v + d := by unfold u d; omega
  have eq : u*f.D = M*level f c v := by
    unfold u
    rw [Nat.mul_right_comm,Nat.div_mul_cancel cl.div]
  have l := Nat.mul_le_mul_right f.D lo
  have r := Nat.mul_le_mul_right f.D hi
  rw [Nat.add_mul,eq] at l
  rw [Nat.add_mul,eq] at r
  exact ⟨l,r⟩

end QueensV
