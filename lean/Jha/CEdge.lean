import Jha.CDefs
import Mathlib.Algebra.Field.ZMod

/-! The two horizontal edges of the finite WZ rectangle. -/
namespace Jha.C
open Finset TrivSqZeroExt

/-- The factors at the two positions differ by p and each equals ε. -/
theorem top_zero {p m k : ℕ} [Fact p.Prime] (hp : 5 < p) (hm : 2*m+1=p)
    (hk : 1 ≤ k) (hkm : k ≤ m) : f p m k = 0 := by
  let j := 2*m-k
  have hj : j ∈ range (5*m+1) := mem_range.mpr (by unfold j; omega)
  have hjp : j+p ∈ (range (5*m+1)).erase j := by
    rw [mem_erase, mem_range]
    unfold j
    omega
  have hp0 : (p : A p) = 0 := by
    apply TrivSqZeroExt.ext <;> simp
  have hz : pt p k - 2*(m : A p) + (j : A p) = DualNumber.eps := by
    unfold pt j
    rw [Nat.cast_sub (by omega : k ≤ 2*m), Nat.cast_mul, Nat.cast_two]
    ring
  have hzp : pt p k - 2*(m : A p) + ((j+p : ℕ) : A p) = DualNumber.eps := by
    rw [Nat.cast_add, hp0, add_zero, hz]
  have hr : rise (pt p k - 2*(m : A p)) (5*m+1) = 0 := by
    unfold rise
    rw [← mul_prod_erase _ _ hj, ← mul_prod_erase _ _ hjp, hz, hzp,
      ← mul_assoc, DualNumber.eps_mul_eps, zero_mul]
  simp [f, F, U, hr]

/-- The first row consists of the linear coefficients of 2/(k+ε)^3. -/
theorem initial {p m k : ℕ} [Fact p.Prime] (hp : 5 < p) (hm : 2*m+1=p)
    (hk : 1 ≤ k) (hkm : k ≤ m) : f p 0 k = -6 * (((k:ZMod p)^4)⁻¹) := by
  have h : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hk (by omega)
  simp [f, F, U, coeff, rise, pt, two_mul, snd_pow]
  field_simp
  ring

end Jha.C
