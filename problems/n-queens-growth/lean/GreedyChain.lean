import Stopped
import WeightedChain

/-! # A conditional lower bound from a product of transition probabilities

Both analytic inputs concern the unconditioned process. The first is the
small probability of a failed history. The second is a lower bound on
the weighted product of inverse conditional probabilities. Each history
is read for k steps, with null symbols after stopping.
-/

namespace QueensGrowth
open QueensGeometry QueensPerm QueensPadding
open QueensChain (chainNumer chainDenom chain_transfer)

def ChainEstimate (k : Nat) (c : Int) (m : Nat) : Prop :=
  ∃ (paths : List (List Cell)) (keep : List Cell → Bool) (w : List Cell → Nat),
    paths.Nodup ∧ (∀ p ∈ paths, p.length ≤ k ∧ ∀ e ∈ p, Valid k e) ∧
    (∀ p ∈ paths, keep p → Successful k c p) ∧
    (∀ p ∈ paths, 0 < w p) ∧
    let M := (paths.map w).sum
    0 < M ∧ ((paths.filter (fun p => !keep p)).map w).sum * (width k * width k) ≤ M ∧
    (target k c m * fact (steps k) ^ (8*m)) ^ M * chainDenom paths w k ^ (8*m) ≤
    (2^(k/2) * (2^k)^(8*m)) ^ M * chainNumer paths w k ^ (8*m)

variable {k m : Nat} {c : Int}

theorem stopped_of_chain (h : ChainEstimate k c m) : StoppedEstimate k c m := by
  obtain ⟨ps,keep,w,nd,ok,good,pos,mass,rare,est⟩ := h
  refine ⟨ps,keep,w,nd,ok,good,?_,mass,rare,
    chain_transfer (K := k) nd (fun p hp => (ok p hp).1) pos est⟩
  intro z hz
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
  exact pos p hp

theorem greedy_of_chain (hk : 2^(64*m) ≤ k) (h : ChainEstimate k c m) :
    GreedyEstimate k c m :=
  greedy_of_full hk (full_of_stopped (stopped_of_chain h))

def ChainLowerInput (c : Int) : Prop :=
  ∀ m, 0 < m → Eventually (fun k => ChainEstimate k c m)

theorem lower_of_chain (h : ChainLowerInput c) : LowerInput c := by
  apply lower_of_full
  intro m hm
  obtain ⟨N,hN⟩ := h m hm
  exact ⟨N,fun k hk => full_of_stopped (stopped_of_chain (hN k hk))⟩

theorem sharp_of_chain (hc : c = 0 ∨ c = 1)
    {reference : Nat → List AugEdge → Nat} (lo : ChainLowerInput c)
    (hi : UpperInput c reference) :
    SameRate (fun k => A k c ^ 4) (fun k => Q (orderNat k c)) ∧
    SameRate (fun k => (2^k * (A k c / 2^k)) ^ 4) (fun k => Q (orderNat k c)) :=
  sharp_of_estimates hc (lower_of_chain lo) hi

#print axioms greedy_of_chain
#print axioms sharp_of_chain
end QueensGrowth
