import Product

namespace QueensUpper
open QueensPadding QueensPerm QueensChain QueensMass

theorem countdown (K : Nat) :
    mult (List.range K) (fun i => K-i) = fact K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [List.range_succ_eq_map, mult_cons, Nat.sub_zero, fact, ← ih]
    unfold mult
    simp [List.map_map, Function.comp_def]

def overhead (k : Nat) := ((3*k)^(3*k))^8 * fact (3*k)^4

variable {k : Nat} {c : Int}

theorem score_step (q : AugEdge → Nat) (i : Nat) (hvol :
    3 * total (ordered k c) (fun X => arity (nextAt i X)) = 8 * (ordered k c).length)
    (hshort :
    3 * total (ordered k c) (fun X => 4 - arity (nextAt i X)) = 4 * (ordered k c).length) :
    chosen (ordered k c) i (cost (3*k) i q) ^ 3 =
    chosen (ordered k c) i q ^ 3 *
    ((3*k) ^ 8 * (3*k-i) ^ 4) ^ (ordered k c).length := by
  unfold chosen cost
  rw [mult_mul, mult_mul, mult_power, mult_power, Nat.mul_pow, Nat.mul_pow (mult _ _), Nat.mul_pow ((3*k)^8),
    ← Nat.pow_mul (3*k), ← Nat.pow_mul (3*k-i), ← Nat.pow_mul (3*k), ← Nat.pow_mul (3*k-i),
    Nat.mul_comm _ 3, Nat.mul_comm (total _ _) 3, hvol, hshort, Nat.mul_assoc]

theorem score_general (q : AugEdge → Nat) (w : Nat)
    (qw : mult (List.range (3*k)) (fun i => chosen (ordered k c) i q) = w)
    (hvol : ∀ i < 3*k,
      3 * total (ordered k c) (fun X => arity (nextAt i X)) = 8 * (ordered k c).length)
    (hshort : ∀ i < 3*k,
      3 * total (ordered k c) (fun X => 4 - arity (nextAt i X)) = 4 * (ordered k c).length) :
    score k c q ^ 3 =
      w ^ 3 * overhead k ^ (ordered k c).length := by
  unfold score cumulative
  rw [← power_product]
  have eq := mult_congr (xs := List.range (3*k))
    (fun i hi => score_step q i (hvol i (List.mem_range.mp hi)) (hshort i (List.mem_range.mp hi)))
  rw [eq, mult_mul, power_product, qw, power_product, mult_mul,
    mult_const, List.length_range]
  have hc' : mult (List.range (3*k)) (fun i => (3*k-i)^4) = fact (3*k)^4 := by
    rw [← countdown, ← power_product]
  rw [hc', QueensGrowth.pow_flip (3*k) 8]
  rfl

theorem energy_pos (k : Nat) (c : Int) : 0 < energy k c := by
  apply QueensGrowth.prod_pos
  intro z hz
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp hz
  cases n with
  | zero => exact Nat.zero_lt_one
  | succ _ => exact Nat.pow_pos (Nat.succ_pos _)

end QueensUpper
