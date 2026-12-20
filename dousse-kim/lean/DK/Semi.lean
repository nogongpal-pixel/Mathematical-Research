import DK.Pos

/-! Removing a denominator factor and positivity for the interval semigroup. -/
noncomputable section
namespace DK
open PowerSeries Finset

/-- Cancel the factor with exponent `j`, leaving a product of geometric series. -/
theorem pos_chop {a l j : ℕ} (ha : 0 < a) (hj : a ≤ j) (hj' : j < a+l) :
    Pos ((1-q^j)*recip a l) := by
  rw [recip, ← mul_prod_erase (range l) (fun i => geom (a+i))
    (mem_range.mpr (show j-a < l by omega)), Nat.add_sub_of_le hj, ← mul_assoc,
    geom_cancel (show 0 < j by omega), one_mul]
  exact prod_induction _ Pos (fun _ _ => Pos.mul) pos_one (fun _ _ => pos_geom (by omega))

private theorem chop_add {x y : ℕ} {P : R}
    (hx : Pos ((1-q^x)*P)) (hy : Pos ((1-q^y)*P)) :
    Pos ((1-q^(x+y))*P) := by
  rw [pow_add, show (1-q^x*q^y)*P = (1-q^x)*P+q^x*((1-q^y)*P) by ring]
  exact hx.add ((pos_pow x).mul hy)

/-- Every integer above `m` except `2*m+1` is a sum of elements of `[m+1, 2*m]`.
At `3*m+2`, subtract `m+2` to avoid the exceptional remainder. -/
private theorem pos_interval {m N : ℕ} (hm : 2 ≤ m) (hN : m+1 ≤ N) (h : N ≠ 2*m+1) :
    Pos ((1-q^N)*recip (m+1) m) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hs : N ≤ 2*m
    · exact pos_chop (by omega) hN (by omega)
    · obtain ⟨j, k, rfl, hj, hj', hk, hk'⟩ :
          ∃ j k : ℕ, N = j+k ∧ m+1 ≤ j ∧ j ≤ 2*m ∧ m+1 ≤ k ∧ k ≠ 2*m+1 :=
        if he : N = 3*m+2 then ⟨m+2, 2*m, by omega⟩ else ⟨m+1, N-(m+1), by omega⟩
      exact chop_add (pos_chop (by omega) hj (by omega)) (ih k (by omega) hk hk')

/-- Coefficientwise positivity for the one-factor numerator. -/
theorem pos_B_one {m N : ℕ} (hm : 2 ≤ m) (hN : m+1 ≤ N) (h : N ≠ 2*m+1) :
    Pos (B m 1 N) := by
  simpa [B, minus, recip] using pos_interval hm hN h

end DK
end
