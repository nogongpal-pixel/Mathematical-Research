import VHazard
import VMean
import TermRatio
import VJoint

namespace QueensV
open QueensGeometry QueensGreedy QueensOrient QueensWalk QueensSwitch QueensChain
open QueensGrowth (steps width)

variable {k i M H E : Nat} {f : Density k} {c : Int} {p : List Cell} {v : V} {e : Cell}

def contribution (f : Density k) (c : Int) (M i : Nat) (v : V) (e : Cell) :=
  if v ∈ verts c e then r f c i v * t f c M i e else 0

theorem updated (f : Density k) (c : Int) (M : Nat) (p : List Cell) (v : V) (x : Cell) :
    nextX f c M p v x =
    total (moves k c p) (fun e => response c v e (contribution f c M p.length v e)
      (contribution f c M (p.length+1) v e) x) := by
  by_cases hit : v ∈ verts c x
  · simp only [nextX,response,if_pos hit]; rfl
  have eq : moves k c (p++[x]) = (moves k c p).filter (fun e => decide (Apart c x e)) := by
    simp [moves,boardMoves,List.filter_filter,List.all_append,Bool.and_comm]
  simp only [nextX,response,if_neg hit,X,eq,List.length_append,List.length_cons,List.length_nil,
    QueensPadding.total_filter,decide_eq_true_eq]
  rfl

theorem ratio_bound (hc : c=0 ∨ c=1) (b : Balanced f c H) (cl : Clear f c M)
    (hi : p.length < steps k) (hr : 2 ≤ k-p.length) (tol : 8*width k^16*E ≤ M)
    (est : VertexEstimate f c p M (A f c M p.length*f.D) E)
    (obs : ∀ x ∈ moves k c p, ∀ u ∈ verts c x,
      Close (X f c M p u * f.D) (M*level f c u) (E*f.D))
    (lh : 0 < H) (he : e ∈ moves k c p) (v : V) :
    let R := k - p.length
    let a := contribution f c M p.length v e
    let y := contribution f c M (p.length+1) v e
    a ≤ y ∧ (y-a)*R ≤ 14*a ∧
    Close (total (moves k c p) (fun x => score f c p.length x * response c v e a y x) * R^2 * M)
      (Z f c p * a * R^2 * M) (a * Z f c p * (12*E*R+226*fieldSize H*M)) := by
  dsimp only
  by_cases hv : v ∈ verts c e
  · have hu (u) (h : u ∈ verts c e) :=
      hazard_local b.strict cl.pos hi tol est (obs e he u h)
    have legal : ∀ x ∈ moves k c p, x ∈ edges k := fun _ h => moves_edge h
    have small := fun x (hx : x ∈ moves k c p) => move_max b cl hi tol est hx
    have joint := joint_bounds hc (nd_moves k c p) legal (moves_edge he) hv small
      (fun u h => (hu u h).2)
    have len : ((verts c e).erase v).length = 3 := by rw [List.length_erase_of_mem hv,verts_length]
    obtain ⟨inc,step,close⟩ := term_ratio (h := hits c (moves k c p) (score f c p.length))
      len (fun u _ => r_pos b.strict (by omega : p.length < k) u)
      (fun u _ => r_level b.strict u) hr (scaled_update cl b.strict hi hr (moves_edge he) hv)
      (fun u h => (hu u (List.mem_of_mem_erase h)).1)
    simp only [contribution,if_pos hv]
    exact ⟨inc,step,mean_error rfl (fun x hx g ap => (apart_iff (legal x hx)
      (moves_edge he)).mp ap v g hv) (Nat.mul_pos lh (Nat.pow_pos (Nat.succ_pos _)))
      cl.pos inc step close joint.1 joint.2.1 joint.2.2⟩
  simp [contribution,hv,response,Close,total_const]

#print axioms ratio_bound
end QueensV
