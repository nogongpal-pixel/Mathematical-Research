import Balanced
import WeightLabels

/-! Each edge contributes its full weight to exactly two distinct
primary endpoints. Summing the pointwise discrepancies bounds the
total deviation from k times the common denominator. -/

namespace QueensGreedy
open QueensGeometry QueensOrient QueensChain QueensMass

variable {k H : Nat} {f : Density k} {c : Int}

theorem primary_sum (f : Density k) :
    total (indices k) (primaryScore (edges k) f.w) = 2 * sumW f := by
  unfold primaryScore
  rw [interchange,sumW,Nat.mul_comm 2 (total _ _),← total_mul]
  apply QueensWalk.total_eq
  intro e he
  have v := (mem_edges.mp he).1
  let ends := [e.1,e.2]
  have nd : ends.Nodup := by simpa [ends] using v.2.2.2.2
  have covered : ∀ j ∈ ends, j ∈ indices k := by
    intro j hj
    simp only [ends,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl
    · exact mem_indices.mpr ⟨v.1,v.2.1⟩
    exact mem_indices.mpr ⟨v.2.2.1,v.2.2.2.1⟩
  calc
    _ = total (indices k) (fun j => hits ends j * f.w e) := by
      apply QueensWalk.total_eq
      intro j _
      have hit : j ∈ ends ↔ Primary e j := by simp [ends,Primary]
      by_cases h : Primary e j
      · rw [if_pos h,hits_eq nd (hit.mpr h),Nat.one_mul]
      rw [if_neg h,no_hit (fun hj => h (hit.mp hj)),Nat.zero_mul]
    _ = _ := by
      rw [total_mul,total_hits_subset (nd_indices k) covered,Nat.mul_comm]
      rfl

private theorem absolute_deviation {α : Type} (S : List α) (w : α → Nat) (D : Nat) :
    ((total S w : Int) - ((S.length*D:Nat):Int)).natAbs ≤
      total S (fun x => ((w x:Int) - D).natAbs) := by
  induction S with
  | nil => simp
  | cons x xs ih =>
    rw [total_cons,List.length_cons,Nat.succ_mul,total_cons]
    omega

theorem Balanced.sum (b : Balanced f c H) (hk : 0 < k) :
    ((sumW f : Int) - ((k*f.D : Nat) : Int)).natAbs ≤ H*f.D := by
  let W := primaryScore (edges k) f.w
  let dev := fun j => ((W j:Int) - f.D).natAbs
  have bound : total (indices k) dev * k ≤ 2 * (H*f.D) * k := by
    rw [← total_mul]
    refine Nat.le_trans (show _ ≤ total (indices k) (fun _ => H*f.D) from ?_) ?_
    · exact total_le fun j hj => by rw [Nat.mul_comm]; exact b.primary j hj
    rw [total_const,indices_length]
    exact Nat.le_of_eq (by ac_rfl)
  have totalBound := Nat.le_trans (absolute_deviation (indices k) W f.D)
    (Nat.le_of_mul_le_mul_right bound hk)
  unfold W at totalBound
  rw [primary_sum,indices_length,Nat.mul_assoc 2 k] at totalBound
  omega

#print axioms Balanced.sum
end QueensGreedy
