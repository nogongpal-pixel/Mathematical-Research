import Four.GSArith
import Four.GSConcrete
import Four.GSGasper
import Four.GSAtOne
import Four.GSPrime
import Four.GSBounds

/-!
# Guo–Schlosser, fourth powers

The cutoff B is inclusive. The conclusion is divisibility of the reduced
numerator in ℚ[X]. For composite n it makes no assertion at proper divisors
of n. The ordinary specialization concerns a reduced numerator in ℤ.
-/
namespace Four.GS
open Polynomial
variable {n d B : ℕ} {r : ℤ}

private lemma cutoff {D M m l : ℕ} (a : Params d n D M m l r)
    (hB : B = n - ((2*(n:ℤ)+r)/d).toNat ∨ B = n-1) :
    (B+1 = M+1 ∨ B+1 = n) ∧ B+1 ≤ n := by
  have hM := a.formulas.2
  have := a.small
  omega

/-- Theorem 3.1, with both cutoffs, including negative r. -/
theorem fourth_power (hd : 5 ≤ d) (ho : Odd d) (hr : Odd r) (hrd : r ≤ (d:ℤ)-4)
    (hc : Nat.Coprime d r.natAbs) (hn : (d:ℤ)-r ≤ 2*n) (hv : (d:ℤ) ∣ 2*n+r)
    (hB : B = n - ((2*(n:ℤ)+r)/d).toNat ∨ B = n-1) :
    cyclotomic n ℚ ^ 4 ∣ (qSum d (((d:ℤ)-r-2)/2).toNat r (B+1)).num := by
  obtain ⟨D, M, m, l, a⟩ := params hd ho hr hrd hc hn hv
  exact a.formulas.1 ▸ at_cyclotomic a (gasper a q_ne q_inf) (cutoff a hB).1

/-- Specialization at q = 1, for both inclusive upper indices. -/
theorem prime_specialization (hd : 5 ≤ d) (ho : Odd d) (hr : Odd r) (hrd : r ≤ (d:ℤ)-4)
    (hc : Nat.Coprime d r.natAbs) (hn : (d:ℤ)-r ≤ 2*n) (hv : (d:ℤ) ∣ 2*n+r)
    (hB : B = n - ((2*(n:ℤ)+r)/d).toNat ∨ B = n-1) (hp : n.Prime) :
    (n:ℤ)^4 ∣ (ordinarySum d r (B+1)).num := by
  obtain ⟨D, M, m, l, a⟩ := params hd ho hr hrd hc hn hv
  exact prime_dvd hp (atOne a hp (cutoff a hB).2)
    (a.formulas.1.symm ▸ fourth_power hd ho hr hrd hc hn hv hB)

/-- Second case of Guo–Schlosser Conjecture 1. -/
theorem conjecture_one_fourth (hd : 5 ≤ d) (ho : Odd d) (hv : (d:ℤ) ∣ 2*n+1) :
    cyclotomic n ℚ ^ 4 ∣ (qSum d ((d-3)/2) 1 n).num := by
  have h := fourth_power hd ho odd_one (by omega) (by simp) (plus_bound hv) hv (Or.inr rfl)
  have := plus_bound hv
  simpa only [show (((d:ℤ)-1-2)/2).toNat = (d-3)/2 by omega,
    show n-1+1 = n by omega] using h

/-- Second case of Guo–Schlosser Conjecture 2. -/
theorem conjecture_two_fourth (hd : 5 ≤ d) (ho : Odd d) (hn : 1 < n)
    (hv : (d:ℤ) ∣ 2*n-1) :
    cyclotomic n ℚ ^ 4 ∣ (qSum d ((d-1)/2) (-1) n).num := by
  have hv' : (d:ℤ) ∣ 2*n+(-1) := hv
  have h := fourth_power hd ho (Odd.neg odd_one) (by omega) (by simp) (minus_bound hn hv') hv' (Or.inr rfl)
  simpa only [show (((d:ℤ)-(-1)-2)/2).toNat = (d-1)/2 by omega,
    show n-1+1 = n by omega] using h

end Four.GS
