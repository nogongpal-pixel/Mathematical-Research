import RootLimit

/-!
# Coarse power bounds from a single greedy estimate

The proof uses just one positive lower test on ordinary placements, the
greedy estimate at m = 1 and the verified cost of completing a history.
It does not use the exposure estimate or the toroidal counting theorem.
-/
namespace QueensGrowth
open QueensPerm

theorem fact_power (n : Nat) : fact n ≤ n^n := by
  induction n with
  | zero => simp [fact]
  | succ m ih =>
    rw [fact, Nat.pow_succ, Nat.mul_comm (m+1)]
    exact Nat.mul_le_mul_right _ (Nat.le_trans ih (Nat.pow_le_pow_left (Nat.le_succ m) _))

theorem ordinary_upper (n : Nat) : Q n ≤ n^n := by
  unfold Q ordinary
  apply Nat.le_trans (List.filter_sublist.length_le)
  rw [length_permute, List.length_range]
  exact fact_power n

variable {L U : Test} {c : Int} {a b k : Nat}

private theorem one_greedy (hc : c = 0 ∨ c = 1) (large : 2^(48*1) ≤ k)
    (h : GreedyEstimate k c 1) : Q (orderNat k c)^2 ≤ (2^k * A k c)^8 := by
  have g : Q (orderNat k c)^2 ≤ 2^k * (A k c * script k)^8 := lower_finite hc h
  have loss : script k ^ 8 ≤ 2^k := script_small large
  calc
    _ ≤ 2^k * (A k c * script k)^8 := g
    _ = 2^k * script k ^ 8 * A k c ^ 8 := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ 2^k * 2^k * A k c ^ 8 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ loss)
    _ ≤ _ := by
      rw [Nat.mul_pow, ← Nat.pow_two]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (by decide))

theorem greedy_power (hc : c = 0 ∨ c = 1) (ha : 0 < a) (hb : 0 < b)
    (test : Eventually (fun n => (a*n)^n ≤ b^n * Q n))
    (greedy : Eventually (fun k => GreedyEstimate k c 1)) :
    Eventually (fun k => k^k ≤ (4*b)^k * B k c) := by
  obtain ⟨N,low⟩ := test
  obtain ⟨M,history⟩ := greedy
  refine ⟨N+M+b+2^(48*1),?_⟩
  intro k hk
  have size : orderNat k c = 4*k ∨ orderNat k c = 4*k+1 := by unfold orderNat; omega
  have hkn : k ≤ a * orderNat k c := Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ ha)
  have cmp := lower_adjust size hb (Nat.le_trans (by omega) hkn) (low _ (by omega))
  have bound := one_greedy hc (k := k) (by omega) (history _ (by omega))
  apply le_pow_cancel (d := 8) (by decide)
  calc
    (k^k)^8 ≤ ((a * orderNat k c)^k)^8 :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left hkn _) _
    _ = (((a * orderNat k c)^k)^4)^2 := Nat.pow_mul _ 4 2
    _ ≤ ((b^k)^4 * Q (orderNat k c))^2 := Nat.pow_le_pow_left cmp _
    _ = (b^k)^8 * Q (orderNat k c)^2 := by rw [Nat.mul_pow, ← Nat.pow_mul]
    _ ≤ (b^k)^8 * (2^k * A k c)^8 := Nat.mul_le_mul_left _ bound
    _ = _ := by
      rw [← Nat.mul_pow, factor, Nat.mul_pow 4, show (4:Nat) = 2*2 by rfl, Nat.mul_pow 2 2]
      ac_rfl

/-- Uniform version on k ≥ 4, suitable for loss estimates with constants. -/
theorem greedy_power_uniform (hc : c = 0 ∨ c = 1) (r : RoundedTests L U)
    (simkin : OrdinaryRoots L U) (hab : L a b) (lo : LowerInput c) :
    ∃ D : Nat, ∀ k ≥ 4, k^k ≤ D^k * B k c := by
  obtain ⟨ha,hb⟩ := r.lower_pos a b hab
  obtain ⟨N,eventual⟩ := greedy_power hc ha hb (simkin.1 a b hab) (lo 1 (by decide))
  refine ⟨max N (4*b),?_⟩
  intro k hk
  by_cases h : N ≤ k
  · exact Nat.le_trans (eventual k h)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
  exact Nat.le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.le_mul_of_pos_right _ (positive hc hk))

#print axioms greedy_power_uniform
end QueensGrowth
