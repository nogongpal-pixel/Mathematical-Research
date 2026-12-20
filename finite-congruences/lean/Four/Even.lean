import Four.NiPoly

/-! The even Watson evaluation, with denominators multiplied through. -/
namespace Four.Ni
open Finset
variable {R : Type*} [CommRing R]

lemma even_denom_unit {Q : R} {u : ℕ → R} (k : ℕ)
    (hu : ∀ j ≤ 2*k, poch Q Q j * u j = 1) :
    IsUnit (poch (Q^2) (Q^2) k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : 1-Q*Q^(2*k+1) = 1-Q^2*(Q^2)^k := by
      rw [← pow_mul, pow_succ]
      ring
    rw [poch_succ, ← h]
    have h' := hu (2*k+1+1) (by omega)
    rw [poch_succ] at h'
    exact (ih (fun j hj => hu _ (by omega))).mul
      (IsUnit.mul_iff.mp (isUnit_of_mul_eq_one _ _ h')).2

theorem watson_even (Q x : R) (u v : ℕ → R) (k : ℕ)
    (hx : x*Q^(2*k) = 1) (hu : ∀ j ≤ 2*k, poch Q Q j * u j = 1)
    (hv : ∀ j ≤ 2*k, poch Q (-Q) j * v j = 1) :
    poch (Q^2) (Q^2) k ^ 2 * watson Q x u v (2*k) =
      Q^k * poch (Q^2) Q k ^ 2 := by
  induction k generalizing x with
  | zero =>
    have h := hu 0 (by omega)
    have h' := hv 0 (by omega)
    simp only [poch_zero, one_mul] at h h'
    simp [watson,h,h']
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+2 by omega] at hx hu hv ⊢
    have h := watson_step Q x u v (2*k) hx hu hv
    have hz : x*Q*Q*Q^(2*k) = 1 := by
      rw [← hx, pow_succ, pow_succ]
      ring
    have step := ih _ hz (fun i hi => hu i (by omega)) (fun i hi => hv i (by omega))
    rw [poch_succ, poch_succ, ← pow_mul, show Q^2*Q^(2*k) = Q^(2*k+2) by
        rw [mul_comm, ← pow_add], ← pow_succ' Q (2*k), mul_pow, mul_assoc, h, pow_succ Q k]
    linear_combination Q*(1-Q^(2*k+1))^2 * step

end Four.Ni
