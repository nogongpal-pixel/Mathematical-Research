import Variational
import Twice

/-! A reference with weights 2 for real edges and 1 for auxiliary
edges gives an upper estimate with no probabilistic or counting inputs. -/
namespace QueensUpper
open QueensPadding QueensGrowth QueensPerm QueensChain QueensShift QueensMass
variable {k d : Nat} {c : Int}

theorem twice_product (hc : c=0 ∨ c=1) (k : Nat) :
    mult (List.range (3*k)) (fun i => chosen (ordered k c) i twice) =
      (2^k)^(ordered k c).length := by
  rw [marginal_product (pool k) (nd_pool k) _ _ (pool_sup hc)
      (fun _ hx => (ordered_properties hc hx).2), pool, mult_append, mult_map, mult_map]
  simp only [twice,Nat.one_pow,mult_const,Nat.one_pow,Nat.mul_one]
  rw [mult_power, ← Nat.pow_mul, Nat.mul_comm k]
  exact congrArg (fun i => 2^i) (total_real hc k)

theorem uniform_chain (hc : c=0 ∨ c=1) (hd : 0 < d) (hk : scale d ≤ k)
    (large : 22*threshold d ≤ k) :
    let N := (ordered k c).length
    (N^d)^N * score k c twice ^ d ≤ (2^k * baseline k ((4*k)*(3*k)) ^ d)^N := by
  have small : ∀ X : List AugEdge, (∀ e ∈ X, e ∈ pool k) → X.Nodup → X.length ≤ 11*k →
      (X.map twice).sum ≤ 22*k := by
    intro X _ _ len
    have h : QueensChain.total X twice ≤ QueensChain.total X (fun _ => 2) :=
      total_le (fun e _ => by cases e <;> simp [twice])
    rw [total_const] at h
    exact Nat.le_trans h (by omega)
  have h : 22*k * threshold d ≤ QueensChain.total (pool k) twice := by
    rw [Nat.mul_right_comm]
    exact Nat.le_trans (Nat.mul_le_mul_right _ large)
      (by rw [← Nat.pow_two]; exact (uniform_total k).1)
  have b : QueensChain.total (pool k) twice ≤ 4*k*(3*k) := by
    refine Nat.le_trans (uniform_total k).2 (Nat.le_of_eq ?_)
    rw [show 12=4*3 by decide, Nat.pow_two]
    ac_rfl
  have a := weighted_bound hc hd hk twice (nd_pool k) (fun _ he => mem_pool.mp he)
    (pool_sup hc) small h
  exact Nat.le_trans a (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left b _)) _)) _)

def cap (k : Nat) := ((4*k)^(3*k))^3 * fact (3*k)^5

theorem unconditional_upper (hc : c=0 ∨ c=1) (hd : 0 < d) (hk : scale d ≤ k)
    (hk' : 4 ≤ k) (large : 22*threshold d ≤ k) :
    (A k c ^ 3 * penalty k)^d ≤ (2^k)^3 * cap k ^ d := by
  let N := (ordered k c).length
  let U := baseline k ((4*k)*(3*k))
  have a : (N^d)^N * score k c twice ^ d ≤ (2^k * U^d)^N := uniform_chain hc hd hk large
  have h := Nat.pow_le_pow_left a 3
  rw [Nat.mul_pow, pow_flip (N^d), pow_flip N d, pow_flip (score _ _ _),
    score_general _ _ (twice_product hc k) (arity_thirds hc) (deficit_thirds hc),
    pow_flip (2^k * U^d), Nat.mul_pow (2^k), pow_flip U] at h
  have pos : 0 < U := Nat.mul_pos (Nat.pow_pos (Nat.mul_pos (by omega) (by omega)))
    (Nat.pow_pos (fact_pos _))
  have eq : A k c * copies k = 2^k * N := by
    unfold N
    rw [factor, ordered_count k hc, Nat.mul_assoc]
  have b := cancel_common (Nat.pow_pos pos) (balance k (4*k) _ N eq) h
  have split : volume k (4*k) = (2^k)^3 * cap k := by
    rw [volume,cap,Nat.mul_pow (2^k),Nat.mul_assoc]
  rw [split, Nat.mul_pow ((2^k)^3) (cap k), Nat.mul_comm (((2^k)^3)^d) (cap k ^d),
      ← Nat.mul_assoc ((2^k)^3), Nat.mul_pow ((2^k)^3 * cap k^d)] at b
  have b' : ((2^k) ^ (ordered k c).length) ^ 3 =
      ((2^k)^3)^N := pow_flip _ _ _
  rw [b',pow_flip ((2^k)^3) N d] at b
  exact le_pow_cancel (ord_pos hc hk')
    (Nat.le_of_mul_le_mul_right b (Nat.pow_pos (Nat.pow_pos (Nat.pow_pos
      (Nat.pow_pos (by decide))))))

#print axioms unconditional_upper
end QueensUpper
