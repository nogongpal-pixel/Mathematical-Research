import KS.MixDiv

namespace KS
open Finset

lemma coeff_S_mul (n M : ℕ) (f : Series) (hl : n ≤ M) :
    cf n (S*f) = ∑ i ∈ range (M+1), if 0 < i ∧ i^2 ≤ n then cf (n-i^2) f else 0 := by
  rw [cf,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => cf i S * cf j f)]
  simp only [cf, S, PowerSeries.coeff_mk, sq, ite_mul, zero_mul, one_mul, ← sum_filter]
  symm
  refine sum_bij' (fun i _ => i^2) (fun k _ => k.sqrt) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_range] at hi ⊢
    rw [Nat.sqrt_eq']
    exact ⟨by omega, pow_pos hi.2.1 _, rfl⟩
  · intro k hk
    simp only [mem_filter, mem_range] at hk ⊢
    have hle := Nat.sqrt_le_self k
    have e := hk.2.2
    have hne : k.sqrt ≠ 0 := fun hz => by rw [hz] at e; simp at e; omega
    exact ⟨by omega, by omega, by omega⟩
  · exact fun i _ => Nat.sqrt_eq' i
  · exact fun k hk => (mem_filter.mp hk).2.2
  · exact fun i _ => rfl

end KS
