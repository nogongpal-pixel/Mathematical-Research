import ScoreParts
import Uniform

/-! The finite upper inequality after eliminating auxiliary orderings.
N is the number of ordered histories. E = ∏ qₑ^qₑ for integer marginal
numerators qₑ with denominator N. The cube avoids fractional exponents. -/
namespace QueensUpper
open QueensGrowth QueensShift QueensPerm QueensPadding

def volume (k N : Nat) := (2^k * N^(3*k))^3 * (fact (3*k))^5
def penalty (k : Nat) := (fact (2*k))^3 * ((3*k)^(3*k))^5

theorem balance (k N a n : Nat) (h : a * copies k = 2^k * n) :
    a^3 * penalty k * baseline k (N*(3*k)) ^ 3 =
      n^3 * overhead k * volume k N := by
  have split : baseline k (N*(3*k)) = N^(3*k) * (3*k)^(3*k) * fact (3*k)^4 := by
    unfold baseline
    rw [Nat.mul_pow]
  have h' := congrArg (fun x => x^3) h
  change (a * (fact (2*k) * fact (3*k)))^3 = (2^k * n)^3 at h'
  rw [Nat.mul_pow, Nat.mul_pow (fact (2*k))] at h'
  rw [split, overhead, volume, penalty, Nat.mul_pow (N^(3*k) * _),
      Nat.mul_pow (N^(3*k)), Nat.mul_pow (2^k), ← Nat.pow_mul (fact (3*k))]
  let H := (3*k)^(3*k)
  let J := fact (3*k)
  let F := fact (2*k)
  let L := N^(3*k)
  change a^3 * (F^3 * H^5) * (L^3 * H^3 * J^(4*3)) =
    n^3 * (H^8 * J^4) * ((2^k)^3 * L^3 * J^5)
  rw [show 4*3 = 3 + (4+5) by decide, Nat.pow_add J, Nat.pow_add J 4 5,
    show 8 = 5 + 3 by decide, Nat.pow_add H]
  calc
    _ = (a^3 * (F^3 * J^3)) * (H^5 * H^3 * L^3 * J^4 * J^5) := by ac_rfl
    _ = _ := by
      unfold F J
      rw [h', Nat.mul_pow (2^k) n]
      ac_rfl

theorem cancel_common {a H E w v B d t N : Nat} (hb : 0 < B)
    (eq : w * B = a * H * v)
    (h : (a^d)^N * (E * H^N)^d ≤ (t * B^d)^N) :
    (w^d)^N * E^d ≤ (t * v^d)^N := by
  apply Nat.le_of_mul_le_mul_right (c := (B^d)^N) _ (Nat.pow_pos (Nat.pow_pos hb))
  calc
    _ = ((w*B)^d)^N * E^d := by
      rw [Nat.mul_pow, Nat.mul_pow (w^d)]
      ac_rfl
    _ = ((a^d)^N * (E * H^N)^d) * (v^d)^N := by
      rw [eq, Nat.mul_pow, Nat.mul_pow a H, Nat.mul_pow (a^d * H^d),
        Nat.mul_pow (a^d), Nat.mul_pow E, pow_flip H N]
      ac_rfl
    _ ≤ (t * B^d)^N * (v^d)^N := Nat.mul_le_mul_right _ h
    _ = _ := by rw [Nat.mul_pow t, Nat.mul_pow t]; ac_rfl

variable {k d D : Nat} {c : Int}

theorem ord_pos (hc : c = 0 ∨ c = 1) (hk : 4 ≤ k) : 0 < (ordered k c).length := by
  rw [ordered_count k hc]
  exact Nat.mul_pos (positive hc hk) (copies_pos k)

theorem finite_upper (hc : c=0 ∨ c=1) (hd : 0 < d) (hk : scale d ≤ k)
    (hk' : 4 ≤ k) (lo : k^k ≤ D^k * B k c)
    (large : (massBase D)^threshold d ≤ k) :
    let N := (ordered k c).length
    ((A k c ^ 3 * penalty k)^d)^N * (energy k c ^ 3)^d ≤
      ((2^k)^3 * volume k N ^ d)^N := by
  let N := (ordered k c).length
  let U := baseline k (N*(3*k))
  have a : (N^d)^N * score k c (marginal k c)^d ≤ (2^k * U^d)^N :=
    marginal_bound hc hd hk (by omega) lo large
  have h := Nat.pow_le_pow_left a 3
  rw [Nat.mul_pow, pow_flip (N^d), pow_flip N d, pow_flip (score _ _ _),
    score_general _ _ (product_energy hc k) (arity_thirds hc) (deficit_thirds hc),
    pow_flip (2^k * U^d), Nat.mul_pow (2^k), pow_flip U] at h
  have pos : 0 < U := Nat.mul_pos (Nat.pow_pos
    (Nat.mul_pos (ord_pos hc hk') (by omega))) (Nat.pow_pos (fact_pos _))
  have eq : A k c * copies k = 2^k * N := by
    unfold N
    rw [factor, ordered_count k hc, Nat.mul_assoc]
  exact cancel_common (Nat.pow_pos pos) (balance k N _ N eq) h

#print axioms finite_upper
end QueensUpper
