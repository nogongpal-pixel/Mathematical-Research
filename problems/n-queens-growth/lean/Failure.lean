import FailureCost
import Sharp

/-!
# A full-law lower estimate suffices for the sharp comparison

The outcome list is split into successes and failures. All weights use
one common scale. The hypotheses bound failure mass and the number of
failed outcomes but do not impose any entropy estimate on success itself.
The full-law lower estimate and probabilistic tail bound remain inputs.
-/

namespace QueensGrowth
open QueensPerm QueensGeometry QueensPadding QueensAMGM

def FullGreedyEstimate (k : Nat) (c : Int) (m : Nat) : Prop :=
  ∃ paths : List (List Cell), paths.Nodup ∧ (∀ M ∈ paths, Successful k c M) ∧
    ∃ (weight : List Cell → Nat) (failure : List Nat),
    let w := paths.map weight ++ failure
    (∀ z ∈ w, 0 < z) ∧ 0 < w.sum ∧
    failure.length ≤ (2*k+1)^(2*k) ∧
    failure.sum * (width k * width k) ≤ w.sum ∧
    (target k c m * fact (steps k) ^ (8*m)) ^ w.sum * moment w ^ (8*m) ≤
    (2^(k/2) * (2^k)^(8*m)) ^ w.sum * (w.sum ^ w.sum) ^ (8*m)

variable {k m : Nat} {c : Int}

theorem greedy_of_full (hk : 2^(64*m) ≤ k)
    (h : FullGreedyEstimate k c m) : GreedyEstimate k c m := by
  obtain ⟨paths,nd,success,weight,f,pos,mass,few,rare,est⟩ := h
  obtain ⟨ps,pf⟩ := List.forall_mem_append.mp pos
  rw [sum_append] at rare mass
  have quarter := failure_quarter rare
  refine ⟨paths,nd,success,weight,ps,by omega,?_⟩
  apply entropy_success pf _ _ (conditioning_budget hk few rare _) est
  · exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.pow_pos (by decide)))
  · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _))

def FullLowerInput (c : Int) : Prop :=
  ∀ m, 0 < m → Eventually (fun k => FullGreedyEstimate k c m)

theorem lower_of_full (full : FullLowerInput c) : LowerInput c := by
  intro m hm
  obtain ⟨N,hN⟩ := full m hm
  exact ⟨N + 2^(64*m),fun k hk => greedy_of_full (Nat.le_trans (Nat.le_add_left _ _) hk)
    (hN k (Nat.le_trans (Nat.le_add_right _ _) hk))⟩

theorem sharp_of_full_estimates (hc : c = 0 ∨ c = 1)
    {reference : Nat → List AugEdge → Nat} (lo : FullLowerInput c)
    (hi : UpperInput c reference) :
    SameRate (fun k => A k c ^ 4) (fun k => Q (orderNat k c)) ∧
    SameRate (fun k => (2^k * (A k c / 2^k)) ^ 4) (fun k => Q (orderNat k c)) :=
  sharp_of_estimates hc (lower_of_full lo) hi

#print axioms greedy_of_full
#print axioms sharp_of_full_estimates
end QueensGrowth
