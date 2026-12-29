import AzumaCover
import MarginalLower

/-! Replace the probabilistic failure bound by coverage of failures
by large compensated deviations of adapted raw observations.
The construction of the process, deterministic tracking implications
and lower estimate for the marginal product are still inputs. -/

namespace QueensGrowth
open QueensGeometry QueensOrient QueensPerm QueensAzuma
open QueensChain (InverseBound eventProduct)

def AzumaEstimate (k : Nat) (c : Int) (m : Nat) : Prop :=
  ∃ (paths : List (List Cell)) (keep : List Cell → Bool) (w : List Cell → Nat)
    (a b : Nat → Cell → Nat),
    paths.Nodup ∧ (∀ p ∈ paths, p.length ≤ steps k ∧ ∀ e ∈ p, Valid k e) ∧
    (∀ p ∈ paths, keep p → Successful k c p) ∧
    (∀ p ∈ paths, 0 < w p) ∧
    (∀ i < k, ∀ e ∈ grid k, 0 < b i e) ∧ InverseBound paths w k a b ∧
    let M := (paths.map w).sum
    0 < M ∧ Concentrated paths w (fun p => !keep p) k ∧
    (target k c m * fact (steps k) ^ (8*m)) ^ M * eventProduct paths w k (grid k) b ^ (8*m) ≤
    (2^(k/2) * (2^k)^(8*m)) ^ M * eventProduct paths w k (grid k) a ^ (8*m)

variable {k m : Nat} {c : Int}

theorem marginal_of_azuma (h : AzumaEstimate k c m) : MarginalEstimate k c m := by
  obtain ⟨ps,keep,w,a,b,nd,ok,good,pos,den,inv,mass,cover,est⟩ := h
  exact ⟨ps,keep,w,a,b,nd,ok,good,pos,den,inv,mass,cover.rare pos,est⟩

theorem greedy_of_azuma (hk : 2^(64*m) ≤ k) (h : AzumaEstimate k c m) :
    GreedyEstimate k c m :=
  greedy_of_marginal hk (marginal_of_azuma h)

def AzumaLowerInput (c : Int) : Prop :=
  ∀ m, 0 < m → Eventually (fun k => AzumaEstimate k c m)

theorem lower_of_azuma (h : AzumaLowerInput c) : LowerInput c := by
  apply lower_of_marginal
  intro m hm
  obtain ⟨N,hN⟩ := h m hm
  exact ⟨N,fun k hk => marginal_of_azuma (hN k hk)⟩

#print axioms lower_of_azuma
end QueensGrowth
