import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-! The half-range sum of reciprocal fourth powers in a prime field. -/
namespace Jha.C
open Finset

private lemma full_four {p : ℕ} [Fact p.Prime] (hp : 5 < p) :
    ∑ k ∈ range p, ((k : ZMod p)^4)⁻¹ = 0 := by
  calc
    _ = ∑ x : ZMod p, (x^4)⁻¹ := by
      refine sum_bij (fun k _ => (k : ZMod p)) (by simp) ?_ ?_ (by simp)
      · intro i hi j hj h
        simpa only [ZMod.val_natCast_of_lt (mem_range.mp hi),
          ZMod.val_natCast_of_lt (mem_range.mp hj)] using congrArg ZMod.val h
      · intro x _
        exact ⟨x.val, mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
    _ = ∑ x : ZMod p, x^4 := by
      simp only [← inv_pow]
      exact Equiv.sum_comp (Equiv.inv (ZMod p)) (fun x => x^4)
    _ = 0 := FiniteField.sum_pow_lt_card_sub_one _ _ (by rw [ZMod.card]; omega)

/-- The terms at k and p−k agree, so the full sum is twice the half sum. -/
theorem half_four {p m : ℕ} [Fact p.Prime] (hp : 5 < p) (hm : 2*m+1=p) :
    (∑ k ∈ Finset.range m, (((k : ZMod p) + 1)^4)⁻¹) = 0 := by
  let f (k : ℕ) := ((k : ZMod p)^4)⁻¹
  have hf : (∑ k ∈ range (m+m+1), f k) = 0 := by
    rw [show m+m+1=p by omega]
    exact full_four hp
  have hz : f 0 = 0 := by simp [f]
  have hs : (∑ k ∈ range m, f (m+k+1)) = ∑ k ∈ range m, f (k+1) := by
    rw [← sum_range_reflect (fun k => f (k+1)) m]
    refine sum_congr rfl ?_
    intro k hk
    have hkm := mem_range.mp hk
    have he : ((m+k+1 : ℕ) : ZMod p) = -((m-1-k+1 : ℕ) : ZMod p) := by
      rw [← add_eq_zero_iff_eq_neg, ← Nat.cast_add,
        show m+k+1+(m-1-k+1) = p by omega, ZMod.natCast_self]
    unfold f
    rw [he, show ∀ x : ZMod p, (-x)^4 = x^4 by intro x; ring]
  rw [sum_range_succ', hz, add_zero, sum_range_add, hs, ← two_mul] at hf
  have htwo : (2 : ZMod p) ≠ 0 := by
    simpa using (mt (ZMod.natCast_eq_zero_iff 2 p).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  simpa [f] using (mul_eq_zero.mp hf).resolve_left htwo

end Jha.C
