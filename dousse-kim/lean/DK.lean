import DK.Ordinary
import DK.Assemble

/-! Dousse–Kim, Conjecture 4.4, over the ring of integer formal power series. -/
noncomputable section
namespace DK
open Finset PowerSeries

theorem target_pos {n : ℕ} (hn : 0 < n) : Pos (target n) := by
  by_cases h : n < 3
  · exact small_n hn h
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ n by omega)
  exact assemble (by omega) (ordinary_bound t)

/-- The denominator is a unit. Its inverse is the product of the
geometric series, calculated entirely in ℤ⟦X⟧. -/
theorem inv_product {n : ℕ} (hn : 0 < n) :
    invOfUnit (minus n n) 1 = recip n n := by
  have h0 : constantCoeff (minus n n) = (↑(1 : ℤˣ) : ℤ) := by
    simp [minus, map_prod, q, Nat.ne_of_gt hn, Nat.add_eq_zero]
  calc
    _ = invOfUnit (minus n n) 1 * (minus n n * recip n n) := by rw [minus_cancel hn, mul_one]
    _ = _ := by rw [← mul_assoc, invOfUnit_mul _ _ h0, one_mul]

/-- All coefficients of the overpartition series in Conjecture 4.4. -/
theorem dousse_kim_4_4 (n : ℕ) (hn : 0 < n) (d : ℕ) :
    0 ≤ coeff d (((1-X) * (∏ i ∈ range n, (1+X^(n+i)))) *
      invOfUnit (∏ i ∈ range n, (1-X^(n+i))) 1 + X : PowerSeries ℤ) := by
  change 0 ≤ coeff d ((1-q) * plus n n * invOfUnit (minus n n) 1 + q)
  rw [inv_product hn]
  exact target_pos hn d

end DK
end
