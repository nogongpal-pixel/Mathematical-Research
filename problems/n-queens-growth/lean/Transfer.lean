import Envelope
import MarginalLower
import GreedyPower

/-! Composition of all reductions. The hypotheses are explicit. In
particular the entropy estimates and the ordinary limit are inputs. -/
namespace QueensGrowth
open QueensUpper QueensShift QueensPadding
variable {c : Int} {k m D : Nat} {L U : Test}

theorem finite_comparison (hc : c=0 ∨ c=1)
    (hm : 0 < m) (hk : 4 ≤ k) (hs : scale (16*m) ≤ k)
    (ht : 2^(64*m) ≤ k) (coarse : k^k ≤ D^k * B k c)
    (large : (massBase D)^threshold (16*m) ≤ k)
    (lo : MarginalEstimate k c m) (hi : ProfileBound k c m) :
    (A k c ^ 4)^m ≤ 2^k * Q (orderNat k c)^m ∧
    Q (orderNat k c)^m ≤ 2^k * (A k c ^ 4)^m := by
  have h₁ : ((A k c ^ 4)^m)^2 = A k c ^ (8*m) := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm m 2, ← Nat.mul_assoc]
  have h₂ : (Q (orderNat k c)^m)^2 = target k c m := by
    rw [← Nat.pow_mul, Nat.mul_comm m 2]
    rfl
  have ht' : 2^(48*m) ≤ k := Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) ht
  constructor
  · apply le_pow_cancel (d := 2) (by decide)
    rw [h₁, Nat.mul_pow, h₂]
    exact Nat.le_trans (upper_profile hc hm hs hk coarse large hi)
      (Nat.mul_le_mul_right _ (by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))
  · apply le_pow_cancel (d := 2) (by decide)
    rw [h₂, Nat.mul_pow, h₁]
    refine Nat.le_trans (lower_finite hc (greedy_of_marginal ht lo)) ?_
    rw [Nat.mul_pow, Nat.pow_two, Nat.mul_assoc, Nat.mul_comm (A k c ^ (8*m))]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (script_small ht'))

theorem comparison_of_inputs (hc : c = 0 ∨ c = 1)
    (coarse : ∃ D : Nat, ∀ k ≥ 4, k^k ≤ D^k * B k c)
    (lo : MarginalLowerInput c) (hi : ProfileInput c) :
    SameRate (fun k => A k c ^ 4) (fun k => Q (orderNat k c)) := by
  obtain ⟨D,hD⟩ := coarse
  intro m hm
  obtain ⟨R,hR⟩ := lo m hm
  obtain ⟨S,hS⟩ := hi m hm
  let J := scale (16*m)
  let T := 2^(64*m)
  let V := (massBase D)^threshold (16*m)
  refine ⟨max (max (max R S) 4) (max J (max T V)), ?_⟩
  intro k hk
  have h4 : 4 ≤ k := by omega
  exact finite_comparison hc hm h4 (by change J ≤ k; omega) (by change T ≤ k; omega)
    (hD k h4) (by change V ≤ k; omega) (hR k (by omega)) (hS k (by omega))

/-- Conditional sharp growth for the actual board counts. To interpret
as limits at λ and λ/2 take all positive rational tests below and above λ. -/
theorem conditional_growth (hc : c=0 ∨ c=1) (round : RoundedTests L U)
    (nonempty : ∃ a b, L a b) (ordinaryLimit : OrdinaryRoots L U)
    (lo : MarginalLowerInput c) (hi : ProfileInput c) :
    SameRate (fun k => total (orderNat k c) ^ 4) (fun k => Q (orderNat k c)) ∧
    RootTests c (fun k => total (orderNat k c)) L U ∧
    RootTests c (fun k => total (orderNat k c) / 2^k) (halfTest L) (halfTest U) := by
  obtain ⟨a,b,hab⟩ := nonempty
  have coarse := greedy_power_uniform hc round ordinaryLimit hab (lower_of_marginal lo)
  have rate := comparison_of_inputs hc coarse lo hi
  refine ⟨?_, normalized_roots hc round ordinaryLimit rate⟩
  have eq : ∀ k, total (orderNat k c) = A k c := by
    intro k
    apply total_admissible hc
    unfold orderNat QueensGeometry.order
    omega
  simp only [eq]
  exact rate

#print axioms conditional_growth
end QueensGrowth
