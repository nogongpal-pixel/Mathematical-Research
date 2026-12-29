import VResponse
import VMeanSum
import VJump

/-! Single-move estimates on the actual board, including the event
that an observation is frozen by the newly placed edge. -/
namespace QueensV
open QueensGeometry QueensGreedy QueensOrient QueensWalk QueensSwitch QueensChain
open QueensGrowth (steps width)

theorem free_step {c : Int} (hc : c=0 ∨ c=1) : FreeStep c := by
  intro k H M E f p v hh b cl hi hr _ tol est obs bound
  let S := moves k c p
  let a := contribution f c M p.length v
  let y := contribution f c M (p.length+1) v
  have legal : ∀ x ∈ S, x ∈ edges k := fun _ h => moves_edge h
  have results := fun e (he : e ∈ S) => ratio_bound hc b cl hi hr tol est obs hh he v
  have sum : total S a ≤ 2*M := bound
  have small : ∀ e ∈ S, a e * (k-p.length)^2 ≤ fieldSize H*k*M := by
    intro e he
    unfold a contribution
    split
    · exact weight_vertex b cl (Nat.le_of_lt hi) (by omega) (legal e he) v
    rw [Nat.zero_mul]
    exact Nat.zero_le _
  have zero : ∀ e ∈ S, v ∉ verts c e → a e=0 ∧ y e=0 := by
    intro e _ hv
    simp [a,y,contribution,hv]
  constructor
  · intro x hx
    rw [updated]
    exact jump_bound hc (nd_moves k c p) legal hx sum small
      (fun e he => (results e he).1) (fun e he => (results e he).2.1) zero
  simp only [updated]
  exact mean_sum cl.pos sum (fun e he => (results e he).2.2)

#print axioms free_step
end QueensV
