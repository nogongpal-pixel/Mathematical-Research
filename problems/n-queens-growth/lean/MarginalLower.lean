import GreedyChain
import GreedyMarginal

/-! # From the unconditional edge marginals to the greedy lower estimate

The ratios a(i,e)/b(i,e) can be any rational lower bounds for the
inverse selection probabilities of observed edges. Nulls are omitted.
The remaining product uses only the unconditional mass for each
edge at each time, not the masses of the individual prefixes.
-/

namespace QueensGrowth
open QueensGeometry QueensOrient QueensPerm
open QueensChain (InverseBound eventProduct marginal_transfer)

def MarginalEstimate (k : Nat) (c : Int) (m : Nat) : Prop :=
  ∃ (paths : List (List Cell)) (keep : List Cell → Bool) (w : List Cell → Nat)
    (a b : Nat → Cell → Nat),
    paths.Nodup ∧ (∀ p ∈ paths, p.length ≤ steps k ∧ ∀ e ∈ p, Valid k e) ∧
    (∀ p ∈ paths, keep p → Successful k c p) ∧
    (∀ p ∈ paths, 0 < w p) ∧
    (∀ i < k, ∀ e ∈ grid k, 0 < b i e) ∧ InverseBound paths w k a b ∧
    let M := (paths.map w).sum
    0 < M ∧ ((paths.filter (fun p => !keep p)).map w).sum * (width k * width k) ≤ M ∧
    (target k c m * fact (steps k) ^ (8*m)) ^ M * eventProduct paths w k (grid k) b ^ (8*m) ≤
    (2^(k/2) * (2^k)^(8*m)) ^ M * eventProduct paths w k (grid k) a ^ (8*m)

variable {k m : Nat} {c : Int}

theorem chain_of_marginal (h : MarginalEstimate k c m) : ChainEstimate k c m := by
  obtain ⟨ps,keep,w,a,b,nd,ok,good,pos,den,inv,mass,rare,est⟩ := h
  have sup : ∀ p ∈ ps, ∀ e ∈ p, e ∈ grid k := by
    intro p hp e he
    have v := (ok p hp).2 e he
    exact mem_grid.mpr ⟨mem_indices.mpr ⟨v.1,v.2.1⟩,mem_indices.mpr ⟨v.2.2.1,v.2.2.2.1⟩⟩
  exact ⟨ps,keep,w,nd,fun p hp => ⟨Nat.le_trans (ok p hp).1 (Nat.sub_le _ _),(ok p hp).2⟩,
    good,pos,mass,rare,marginal_transfer (nd_grid k) sup den inv est⟩

theorem greedy_of_marginal (hk : 2^(64*m) ≤ k) (h : MarginalEstimate k c m) :
    GreedyEstimate k c m :=
  greedy_of_chain hk (chain_of_marginal h)

def MarginalLowerInput (c : Int) : Prop :=
  ∀ m, 0 < m → Eventually (fun k => MarginalEstimate k c m)

theorem lower_of_marginal (h : MarginalLowerInput c) : LowerInput c := by
  apply lower_of_chain
  intro m hm
  obtain ⟨N,hN⟩ := h m hm
  exact ⟨N,fun k hk => chain_of_marginal (hN k hk)⟩

#print axioms greedy_of_marginal
#print axioms lower_of_marginal
end QueensGrowth
