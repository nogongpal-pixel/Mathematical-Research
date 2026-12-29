import CandidatePool
import Count

/-!
# Conditional estimate on the mass of a small set

The only counting hypothesis is a coarse lower bound k^k ≤ D^k B.
Weight all candidates of T by k, the rest by one. The total weight
of unrestricted length-3k words is bounded by (23 k²)^(3k), while
the appended permutation factors ensure enough ordered words. Taking
the geometric mean bounds the average number of hits on T. In
particular no independence of the successive edge choices is required.
-/
namespace QueensPadding
open QueensMass QueensGrowth QueensPerm QueensChain

variable {k m D : Nat} {c : Int}

def massBase (D : Nat) := 23^3 * (4^5 * D)

theorem ordered_lower (hc : c=0 ∨ c=1) (lo : k^k ≤ D^k * B k c) :
    k^(6*k) ≤ (4^5 * D)^k * (ordered k c).length := by
  have a := Nat.le_trans (Nat.pow_le_pow_left (show k ≤ 2*k by omega) (2*k)) (fact_lower _)
  have b := Nat.le_trans (Nat.pow_le_pow_left (show k ≤ 3*k by omega) (3*k)) (fact_lower _)
  have h := Nat.mul_le_mul (Nat.mul_le_mul lo a) b
  rw [← Nat.pow_add,← Nat.pow_add,show k+2*k+3*k=6*k by omega] at h
  refine Nat.le_trans h (Nat.le_of_eq ?_)
  rw [length_ordered k hc,Nat.mul_pow (4^5),← Nat.pow_mul,
    show 5*k=2*k+3*k by omega,Nat.pow_add]
  unfold B
  ac_rfl

theorem exp_marginal (hc : c=0 ∨ c=1) (lo : k^k ≤ D^k * B k c)
    (T : List AugEdge) (sub : ∀ e ∈ T, e ∈ pool k)
    (nd : T.Nodup) (len : T.length ≤ 11*k) :
    k ^ total T (marginal k c) ≤ (massBase D) ^ (k * (ordered k c).length) := by
  have size : (pool k).length + T.length*k ≤ 23*k^2 := by
    have h := Nat.mul_le_mul_right k len
    rw [Nat.mul_assoc,← Nat.pow_two] at h
    have := pool_length k
    omega
  have upper : ((pool k).length + T.length*k)^(3*k) ≤
      (massBase D)^k * (ordered k c).length := by
    calc
      _ ≤ (23*k^2)^(3*k) := Nat.pow_le_pow_left size _
      _ = (23^3)^k * k^(6*k) := by
        rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul, show 2*(3*k)=6*k by omega]
      _ ≤ (23^3)^k * ((4^5 * D)^k * (ordered k c).length) :=
        Nat.mul_le_mul_left _ (ordered_lower hc lo)
      _ = _ := by rw [← Nat.mul_assoc,← Nat.mul_pow]; rfl
  have h := exp_sum_bound (nd_pool k) nd sub (nd_ordered k hc)
    (fun _ h => (ordered_properties hc h).2) (pool_sup hc) k
  have h' := Nat.le_trans h (Nat.pow_le_pow_left upper _)
  rw [Nat.mul_pow,← Nat.pow_mul] at h'
  have pos : ∀ n : Nat, 0 < n^n := by
    intro n
    cases n with
    | zero => decide
    | succ n => exact Nat.pow_pos (Nat.succ_pos _)
  exact Nat.le_of_mul_le_mul_right h' (pos _)

theorem small_mass (hc : c=0 ∨ c=1) (hk : 1 < k) (hm : 0 < m)
    (lo : k^k ≤ D^k * B k c) (large : (massBase D)^m ≤ k)
    (T : List AugEdge) (sub : ∀ e ∈ T, e ∈ pool k)
    (nd : T.Nodup) (len : T.length ≤ 11*k) :
    (T.map (marginal k c)).sum ≤ k * (ordered k c).length / m := by
  rw [Nat.le_div_iff_mul_le hm, ← Nat.pow_le_pow_iff_right hk,Nat.pow_mul]
  refine Nat.le_trans (Nat.pow_le_pow_left (exp_marginal hc lo T sub nd len) m) ?_
  rw [← Nat.pow_mul, Nat.mul_comm _ m,Nat.pow_mul]
  exact Nat.pow_le_pow_left large _

theorem expected_marginal (hc : c=0 ∨ c=1) (hk : 1 < k) (hm : 0 < m)
    (lo : k^k ≤ D^k * B k c) (large : (massBase D)^m ≤ k)
    {i : Nat} (hi : i ≤ 3*k) :
    total (ordered k c) (fun X =>
      total (active c (pool k) (X.take i)) (cost (3*k) i (marginal k c))) ≤
    (ordered k c).length * ((ordered k c).length * (3*k) * (3*k-i)^4 +
      (k * (ordered k c).length / m) * (3*k)^4) := by
  rw [← total_marginal hc (nd_pool k) (pool_sup hc)]
  exact expected_bound hc hi (nd_pool k) (fun _ h => mem_pool.mp h)
    (small_mass hc hk hm lo large)

#print axioms small_mass
#print axioms expected_marginal
end QueensPadding
