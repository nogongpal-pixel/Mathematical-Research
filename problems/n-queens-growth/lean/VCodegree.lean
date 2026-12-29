import VBase
import VPair

/-! # Pair incidence and maximum weight of a joint hit -/

namespace QueensV
open QueensGeometry QueensChain QueensOrient

variable {k L R Z : Nat} {c : Int} {S : List Cell} {q : Cell → Nat}
  {u v : V} {e : Cell}

theorem onEdge_of_mem (h : u ∈ verts c e) : onEdge c e u := by
  rcases u with ⟨a,i⟩
  cases a <;> simpa [onEdge,Primary,QueensLabels.Uses,verts,
    QueensGreedy.first,QueensGreedy.second] using h

theorem codegree (hc : c=0 ∨ c=1) (nd : S.Nodup) (legal : ∀ x ∈ S, x ∈ edges k)
    (ne : u ≠ v) :
    (S.filter (fun e => decide (u ∈ verts c e ∧ v ∈ verts c e))).length ≤ 3 := by
  apply Nat.le_trans _ (catalogue_bound c u v)
  apply size_bound (nd.filter _)
  intro y hy
  obtain ⟨mem,h⟩ := List.mem_filter.mp hy
  obtain ⟨a,b⟩ := of_decide_eq_true h
  exact catalogue_mem hc (legal y mem) ne (onEdge_of_mem a) (onEdge_of_mem b)

def both (c : Int) (S : List Cell) (q : Cell → Nat) (u v : V) :=
  total S (fun e => if u ∈ verts c e ∧ v ∈ verts c e then q e else 0)

private theorem filter_mass (S : List Cell) (q : Cell → Nat) (p : Cell → Bool) :
    total S (fun e => if p e then q e else 0) = total (S.filter p) q := by
  induction S with
  | nil => rfl
  | cons e S ih => cases h : p e <;> simp [h,ih]

theorem joint_weight (hc : c=0 ∨ c=1) (nd : S.Nodup) (legal : ∀ x ∈ S, x ∈ edges k)
    (small : ∀ x ∈ S, q x * R^2 ≤ 2*L*Z) (ne : u ≠ v) :
    both c S q u v * R^2 ≤ 6*L*Z := by
  let p := fun e => decide (u ∈ verts c e ∧ v ∈ verts c e)
  have eq : both c S q u v = total (S.filter p) q := by
    rw [both, ← filter_mass]
    simp [p]
  rw [eq,← total_mul]
  calc
    _ ≤ total (S.filter p) (fun _ => 2*L*Z) :=
      total_le fun x hx => small x (List.mem_filter.mp hx).1
    _ = (S.filter p).length * (2*L*Z) := total_const _ _
    _ ≤ 3 * (2*L*Z) := Nat.mul_le_mul_right _ (codegree hc nd legal ne)
    _ = 6*L*Z := by rw [show (6:Nat)=3*2 by rfl]; ac_rfl

#print axioms joint_weight
end QueensV
