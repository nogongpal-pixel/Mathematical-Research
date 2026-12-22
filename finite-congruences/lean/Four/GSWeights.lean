import Four.GSLocal
import Four.Expansion

/-! Transport the unshifted weights and identify their images in ℚ(q). -/
namespace Four.GS
open Finset Reflection.Local

theorem mapW {S R : Type} [CommRing S] [CommRing R] (π : S →+* R)
    (q₀ A C : S) (B : ℕ → S) (d D b : ℕ) :
    π (∑ k ∈ range b, W₀ q₀ A C B d D k) =
      ∑ k ∈ range b, W₀ (π q₀) (π A) (π C) (fun j => π (B j)) d D k := by
  simp only [W₀, map_sum, map_mul, map_sub, map_one, map_pow, map_prod]

theorem weights {S : Type} [CommRing S] (ι : S →+* F)
    {q₀ A C : S} {B : ℕ → S} {n d D b : ℕ} {r : ℤ}
    (hq : ι q₀ = q) (ha : ι A = q^r) (hc : (1-q₀)*C=1)
    (hl : ∀ j : ℕ, j+1 < n → (1-(q₀^d)^(j+1))*B j = 1) (hb : b ≤ n) :
    ι (∑ k ∈ range b, W₀ q₀ A C B d D k) = qSum d D r b := by
  rw [mapW, hq, ha, qSum]
  refine sum_congr rfl (fun k hk => ?_)
  have hstep (j : ℕ) : q^(r+(d:ℤ)*j) = q^r * (q^d)^j := by
    rw [zpow_add₀ q_ne, ← Nat.cast_mul, zpow_natCast, pow_mul]
  have he : 2*(d:ℤ)*k + r = r + d*↑(2*k : ℕ) := by
    rw [add_comm, mul_comm 2, mul_assoc, Nat.cast_mul, Nat.cast_two]
  have hC : (1-q)*ι C = 1 := by
    simpa only [map_mul, map_sub, map_one, hq] using congrArg ι hc
  rw [W₀, he, hstep, div_eq_mul_inv, eq_inv_of_mul_eq_one_right hC]
  refine congrArg (fun t => _ * t^d) (prod_congr rfl (fun j hj => ?_))
  have hB : (1-(q^d)^(j+1))*ι (B j) = 1 := by
    simpa only [map_mul, map_sub, map_pow, map_one, hq] using
      congrArg ι (hl j (lt_of_le_of_lt (mem_range.mp hj) (lt_of_lt_of_le (mem_range.mp hk) hb)))
  rw [hstep, div_eq_mul_inv, pow_mul, eq_inv_of_mul_eq_one_right hB]

end Four.GS
