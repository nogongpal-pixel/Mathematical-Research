import Failure

/-! Stopped traces, including early failures, have length at most k.
At each step one can store an ordered pair of distance indices or the
end-of-trace marker. This bounds failure support without any assumption
on the law. The success event may be any filter that implies Successful. -/

namespace QueensGrowth
open QueensGeometry QueensOrient QueensCompletion QueensPerm QueensAMGM

private def traces (k : Nat) : Nat → List (List Cell)
  | 0 => [[]]
  | t+1 => [] :: (grid k).flatMap fun e => (traces k t).map (List.cons e)

private theorem trace_bound (k t : Nat) : (traces k t).length ≤ (2*k+1)^(2*t) := by
  have count : (grid k).length = (2*k)^2 := by
    have len : (QueensOrient.indices k).length = 2*k := by simp [QueensOrient.indices]
    unfold grid
    rw [flat_length _ (n := 2*k) (by intros; rw [List.length_map, len]),len,Nat.pow_two]
  induction t with
  | zero => simp [traces]
  | succ t ih =>
    rw [traces,List.length_cons,flat_length _ (n := (traces k t).length)
      (by intros; rw [List.length_map]),count,Nat.mul_succ, Nat.pow_add]
    have h : (2*k)^2 + 1 ≤ (2*k+1)^2 := by
      rw [Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.one_mul,Nat.mul_add,Nat.mul_one]
      omega
    calc
      _ ≤ (2*k+1)^(2*t) * (2*k)^2 + (2*k+1)^(2*t) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ ih) (Nat.pow_pos (Nat.succ_pos _))
      _ ≤ _ := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h

private theorem trace_mem {k t : Nat} {p : List Cell}
    (len : p.length ≤ t) (ok : ∀ e ∈ p, Valid k e) : p ∈ traces k t := by
  induction t generalizing p with
  | zero =>
    have eq : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact eq.symm ▸ List.mem_cons_self
  | succ t ih =>
    cases p with
    | nil => exact List.mem_cons_self
    | cons e p =>
      obtain ⟨v,vs⟩ := List.forall_mem_cons.mp ok
      have gridmem : e ∈ grid k :=
        mem_grid.mpr ⟨QueensOrient.mem_indices.mpr ⟨v.1,v.2.1⟩,
          QueensOrient.mem_indices.mpr ⟨v.2.2.1,v.2.2.2.1⟩⟩
      rw [List.length_cons] at len
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨e,gridmem,List.mem_map.mpr ⟨p,ih (by omega) vs,rfl⟩⟩)

theorem stopped_support {k : Nat} {paths : List (List Cell)} (nd : paths.Nodup)
    (ok : ∀ p ∈ paths, p.length ≤ k ∧ ∀ e ∈ p, Valid k e) :
    paths.length ≤ (2*k+1)^(2*k) := by
  refine Nat.le_trans (nodup_bound nd ?_) (trace_bound k k)
  exact fun p hp => trace_mem (ok p hp).1 (ok p hp).2

def StoppedEstimate (k : Nat) (c : Int) (m : Nat) : Prop :=
  ∃ (paths : List (List Cell)) (keep : List Cell → Bool) (weight : List Cell → Nat),
    paths.Nodup ∧ (∀ p ∈ paths, p.length ≤ k ∧ ∀ e ∈ p, Valid k e) ∧
    (∀ p ∈ paths, keep p → Successful k c p) ∧
    let w := paths.map weight
    (∀ z ∈ w, 0 < z) ∧ 0 < w.sum ∧
    ((paths.filter (fun p => !keep p)).map weight).sum * (width k * width k) ≤ w.sum ∧
    (target k c m * fact (steps k) ^ (8*m)) ^ w.sum * moment w ^ (8*m) ≤
    (2^(k/2) * (2^k)^(8*m)) ^ w.sum * (w.sum ^ w.sum) ^ (8*m)

theorem full_of_stopped {k m : Nat} {c : Int} (h : StoppedEstimate k c m) :
    FullGreedyEstimate k c m := by
  obtain ⟨ps,keep,w,nd,ok,good,pos,mass,rare,est⟩ := h
  let fail := fun p => !keep p
  have perm : ((ps.filter keep).map w ++ (ps.filter fail).map w).Perm (ps.map w) := by
    rw [← List.map_append]
    exact (List.filter_append_perm keep ps).map w
  have sz := sum_perm perm
  have mom : moment ((ps.filter keep).map w ++ (ps.filter fail).map w) = moment (ps.map w) :=
    prod_perm (perm.map _)
  refine ⟨ps.filter keep,nd.filter _,?_,w,(ps.filter fail).map w,
    fun _ hz => pos _ (perm.subset hz),?_,?_,?_,?_⟩
  · intro p hp
    exact good p (List.mem_filter.mp hp).1 (List.mem_filter.mp hp).2
  · exact sz.symm ▸ mass
  · rw [List.length_map]
    exact stopped_support (nd.filter _) (fun p hp => ok p (List.mem_filter.mp hp).1)
  · exact Nat.le_trans rare (Nat.le_of_eq sz.symm)
  · rw [sz,mom]
    exact est

#print axioms full_of_stopped
end QueensGrowth
