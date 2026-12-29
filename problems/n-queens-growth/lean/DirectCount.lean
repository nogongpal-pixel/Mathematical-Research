import KernelEstimate
import SwitchCover

/-! # Lower estimates independent of the ordinary count

The comparison number P is arbitrary. In particular it can be a power
of an explicit rational lower test on the grid variational constant.
-/
namespace QueensGreedy
open QueensGeometry QueensOrient QueensCompletion QueensWalk QueensPerm QueensAMGM
open QueensGrowth QueensChain
variable {k m P : Nat} {c : Int} {f : Density k}

def IdealAt (f : Density k) (c : Int) (m P : Nat) : Prop :=
  (P * fact (steps k) ^ (8*m))^(k*f.D) *
      weightedProduct k (reference f) (base f) ^ (8*m) ≤
    (2^(k/4)*(2^k)^(8*m))^(k*f.D) *
      weightedProduct k (reference f) (lower f c) ^ (8*m)

theorem history (large : 2^(192*m) ≤ k) (acc : Accuracy f c) (ideal : IdealAt f c m P) :
    let L := law f c
    (P * fact (steps k)^(8*m))^L.mass * moment (L.paths.map L.weight)^(8*m) ≤
      (2^(k/2)*(2^k)^(8*m))^L.mass * (L.mass^L.mass)^(8*m) := by
  let L := law f c
  have hk := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) large
  have spec := QueensWalk.board_spec k c _ (stop f c) (score_pos f c)
  have inv : InverseBound L.paths L.weight k (lower f c) (base f) := by
    have h : InverseBound L.paths L.weight (steps k) (lower f c) (base f) := by
      apply spec.inverse
      intro p hp i _ e he
      have lt := (List.getElem?_eq_some_iff.mp he).choose
      change lower f c i e * score f c (p.take i).length e ≤
        base f i e * QueensChain.total (boardMoves k c (stop f c) (p.take i)) (score f c (p.take i).length)
      rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt lt)]
      exact inverse_score f c hp he
    exact fun i _ p hp e he => h i (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp he).choose
      (spec.len p hp)) p hp e he
  have supp : ∀ p ∈ L.paths, ∀ e ∈ p, e ∈ grid k :=
    fun _ hp _ he => (List.mem_filter.mp (board_edges hp _ he)).1
  have den : ∀ i < k, ∀ e ∈ grid k, 0 < base f i e := fun i _ e _ => base_pos f hk i e
  have a := event_at (Nat.mul_pos hk f.pos) large den (fun i _ e _ => odds_range f c hk i e)
    acc ideal
  exact chain_transfer (K := k) spec.nd
    (fun p hp => Nat.le_trans (spec.len p hp) (Nat.sub_le _ _)) spec.pos
    (marginal_transfer (nd_grid k) supp den inv a)

theorem counted {ps : List (List Cell)}
    (hc : c=0 ∨ c=1) (nd : ps.Nodup) (good : ∀ p ∈ ps, Successful k c p)
    (h : P * fact (steps k)^(8*m) ≤ 2^k * (2^k)^(8*m) * ps.length^(8*m)) :
    P ≤ 2^k * (A k c * script k)^(8*m) := by
  have hb := path_bound hc (step_sum k) nd good
  change ps.length ≤ B k c * script k * fact (steps k) at hb
  apply Nat.le_of_mul_le_mul_right (c := fact (steps k)^(8*m)) _ (Nat.pow_pos (fact_pos _))
  refine Nat.le_trans h (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)) ?_)
  rw [QueensGrowth.factor,Nat.mul_pow (B k c * script k), Nat.mul_pow (2^k * B k c),
      Nat.mul_pow (2^k), Nat.mul_pow (B k c)]
  exact Nat.le_of_eq (by ac_rfl)

theorem direct_bound (hc : c=0 ∨ c=1) (large : 2^(192*m) ≤ k)
    (acc : Accuracy f c) (ideal : IdealAt f c m P) (fail : Rare f c) :
    P ≤ (2^k)^2 * A k c ^ (8*m) := by
  let L := law f c
  let yes := L.paths.filter (keep k c)
  let no := L.paths.filter (fun p => !keep k c p)
  let s := yes.map L.weight
  let t := no.map L.weight
  have spec := QueensWalk.board_spec k c (score f c) (stop f c) (score_pos f c)
  have perm : (s ++ t).Perm (L.paths.map L.weight) := by
    unfold s t yes no
    rw [← List.map_append]
    exact (List.filter_append_perm _ _).map _
  have sz : (s++t).sum = L.mass := sum_perm perm
  have mom : moment (s++t) = moment (L.paths.map L.weight) := prod_perm (perm.map _)
  have pos : ∀ a ∈ s ++ t, 0 < a := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (perm.subset ha)
    exact spec.pos p hp
  obtain ⟨ps,pt⟩ := List.forall_mem_append.mp pos
  have few : t.length ≤ (2*k+1)^(2*k) := by
    rw [show t = no.map L.weight from rfl,List.length_map]
    apply stopped_support (spec.nd.filter _)
    intro p hp
    have hp' := (List.mem_filter.mp hp).1
    exact ⟨Nat.le_trans (spec.len p hp') (Nat.sub_le _ _), (board_pack hp').bounds⟩
  have h := history large acc ideal
  change (P * fact (steps k)^(8*m))^L.mass * moment (L.paths.map L.weight)^(8*m) ≤
    (2^(k/2)*(2^k)^(8*m))^L.mass * (L.mass^L.mass)^(8*m) at h
  rw [← mom, ← sz] at h
  rw [sum_append] at sz
  have rare : t.sum * (width k * width k) ≤ s.sum+t.sum := by rw [sz]; exact fail
  have hh : 2^(64*m) ≤ k := Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) large
  have lower := entropy_success pt
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.pow_pos (by decide))))
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)))
    (conditioning_budget hh few rare _) h
  have posMass : 0 < L.mass := spec.mass
  have support := entropy_to_support ps (by have := failure_quarter rare; omega) lower
  have len : s.length = yes.length := List.length_map _
  rw [len] at support
  have good : ∀ p ∈ yes, Successful k c p := by
    intro p hp
    obtain ⟨a,b⟩ := List.mem_filter.mp hp
    exact board_success a b
  refine Nat.le_trans (counted hc (spec.nd.filter _) good support) ?_
  rw [Nat.pow_two,Nat.mul_pow, Nat.mul_assoc, Nat.mul_comm (A k c ^ (8*m))]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (script_small
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) large)))

#print axioms direct_bound
end QueensGreedy
