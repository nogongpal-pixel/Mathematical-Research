import VSignals
import VPrimary
import VEdge

/-! On every oriented pack the free primary and label observations bound
all incident scores. Summing over the remaining primary indices gives
the two bounds on the normalized total score. -/
namespace QueensV
open QueensGeometry QueensGreedy QueensOrient QueensSwitch QueensChain QueensWalk
open QueensCompletion (Pack)
open QueensGrowth (steps width)
open QueensTrack (Path Signal)

variable {k H M : Nat} {c j : Int} {p : Path} {e : Cell} {v : V} {f : Density k}

theorem primary_X (f : Density k) (c : Int) (M : Nat) (p : Path) (j : Int) :
    X f c M p (false,j) = A f c M p.length*f.D *
      ((k-p.length)*primaryScore (moves k c p) (score f c p.length) j) := by
  rw [X_hits]
  have h : hits c (moves k c p) (score f c p.length) (false,j) =
      primaryScore (moves k c p) (score f c p.length) j := by
    simp [hits,primaryScore,primary_iff]
  have eq : r f c p.length (false,j) = (k-p.length)*f.D := by
    simp [r,level,Nat.sub_mul]
  rw [h,eq]
  ac_rfl

theorem label_X (bal : Balanced f c H) (short : p.length < k) (M : Nat) (j : Int) :
    X f c M p (true,j)*f.D = A f c M p.length*f.D *
      (residual f c p.length j * labelScore c (moves k c p) (score f c p.length) j) := by
  rw [X_hits]
  have h : hits c (moves k c p) (score f c p.length) (true,j) =
      labelScore c (moves k c p) (score f c p.length) j := by
    apply total_eq
    intro x hx
    simp only [label_iff (moves_edge hx)]
  have eq : r f c p.length (true,j) = residual f c p.length j :=
    (residual_exact f c bal.strict short j).symm
  rw [h,eq]
  ac_rfl

theorem primary_bound (cl : Clear f c M) (hj : j ∈ remaining k p) :
    (((A f c M p.length*f.D * ((k-p.length)*primaryScore (moves k c p)
      (score f c p.length) j) : Nat) : Int) - M).natAbs ≤ maxError (signals f c M) p := by
  obtain ⟨hj,hu⟩ := mem_remaining.mp hj
  have hl : live c p (false,j) := fun x hx h => hu x hx (primary_iff.mp h)
  have h := frozen_bound f M (primary_population.mpr hj) hl
  rw [primary_X,show level f c (false,j) = f.D from rfl,Nat.div_mul_cancel cl.div] at h
  exact h

theorem vertex_estimate (hc : c=0 ∨ c=1) (bal : Balanced f c H) (cl : Clear f c M)
    (pack : Pack k c p) (short : p.length < steps k) (oriented : ∀ e ∈ p, e.1 < e.2) :
    VertexEstimate f c p M (A f c M p.length*f.D) (maxError (signals f c M) p) := by
  have lt : p.length < k := Nat.lt_of_lt_of_le short (Nat.sub_le _ _)
  let a := A f c M p.length*f.D
  let E := maxError (signals f c M) p
  have norm := normalize_remaining (a:=a) (M:=M) (E:=E) pack lt (score f c p.length)
    (fun j hj => by have := primary_bound cl hj; unfold a E; omega)
  have pr : ∀ j ∈ remaining k p, smallPrimary f c p M a E j := by
    intro j hj
    have h := primary_bound cl hj
    unfold smallPrimary a E
    omega
  refine ⟨scale_at cl (Nat.le_of_lt short),norm.1,norm.2,?_⟩
  intro e hm
  have lab : ∀ j, (true,j) ∈ verts c e → smallLabel f c p M a E j := by
    intro j hv
    have h := (close_live cl (edge_population hc (moves_edge hm) hv)
      (move_live pack oriented hm hv)).1
    rw [label_X bal lt M j,show level f c (true,j) = load f c j from rfl,
      Nat.mul_comm (maxError _ _)] at h
    exact h
  exact ⟨pr _ (move_ends hm).1,pr _ (move_ends hm).2,
    lab _ (by simp [verts]),lab _ (by simp [verts])⟩

end QueensV
