import Jha.Regular
import Jha.Factorial

/-! The derivative of the vertical boundary at w = 1. -/

namespace Jha
noncomputable section

private def A (n : ℕ) (w : ℂ) := (w - 2*n - 1) * U n w

private def S (n : ℕ) (w : ℂ) :=
  -((n:ℂ)+1)^5 * (w-2*n-3)*(w-2*n-2)*(w+3*n+1)*(w+3*n+2)*(w+3*n+3) /
    (D n * (w+n+1)^5)

private lemma A_succ (n : ℕ) : A (n+1) = A n * S n := by
  funext w
  simp only [A, U, S, Pi.mul_apply, R, Nat.cast_add, Nat.cast_one]
  rw [show w - 2 * ((n:ℂ) + 1) - 1 = w - 2*n - 3 by ring]
  simp only [div_eq_mul_inv, mul_assoc]
  exact (show ∀ a b c d e : ℂ, a * (b * (c * (d * e))) = d * (b * (c * (a * e)))
    from by intros; ring) _ _ _ _ _

private lemma S_diff (n : ℕ) : DifferentiableAt ℂ (S n) 1 := by
  exact DifferentiableAt.div (by fun_prop) (by fun_prop)
    (mul_ne_zero (D_ne n) (pow_ne_zero 5 (den_ne n 1 (by simp))))

private lemma B_succ (n : ℕ) : B (n+1) = B n * S n 1 := by
  rw [B, B, S, D, show 3*(n+1)+1 = 3*n+1+1+1+1 by omega,
    show 2*(n+1) = 2*n+1+1 by omega, Nat.factorial_succ n,
    Nat.factorial_succ (3*n+1+1+1), Nat.factorial_succ (3*n+1+1),
    Nat.factorial_succ (3*n+1), Nat.factorial_succ (2*n+1), Nat.factorial_succ (2*n),
    pow_succ (-1:ℂ)]
  push_cast
  rw [show (2:ℂ)*n+1+1 = 2*(n+1) by ring, show (4:ℂ)*n+2 = 2*(2*n+1) by ring,
      show 1-2*(n:ℂ)-3 = -(2*(n+1)) by ring, show 1-2*(n:ℂ)-2 = -(2*n+1) by ring,
      add_comm 1 (n:ℂ)]
  field_simp (discharger := exact Nat.cast_add_one_ne_zero n)
  ring

private lemma A_one (n : ℕ) : A n 1 = 0 ∧ HasDerivAt (A n) (B n) 1 := by
  induction n with
  | zero =>
    simp [A, B, U]
    have h := ((hasDerivAt_id' (1:ℂ)).sub_const (2*(0:ℕ):ℂ) |>.sub_const 1).mul
      (U_diff 0 1 (by simp)).hasDerivAt
    rw [show 1 * U 0 1 + (1 - 2 * ((0:ℕ):ℂ) - 1) * deriv (U 0) 1 = 1 by simp [U]] at h
    exact h
  | succ n ih =>
    rw [A_succ, B_succ]
    refine ⟨by simp [ih.1], ?_⟩
    simpa [ih.1] using ih.2.mul (S_diff n).hasDerivAt

private lemma G_eq_A (n : ℕ) :
    G n = A n * (fun w => -P (n+1) (w-1) / D n) := by
  funext w
  simp only [G, A, Pi.mul_apply]
  ring

theorem G_one (n : ℕ) : deriv (G n) 1 = (T n : ℂ) / 6 := by
  have hP : DifferentiableAt ℂ (fun w => -P (n+1) (w-1) / D n) 1 := by
    unfold P
    fun_prop
  rw [G_eq_A, ← B_boundary, ((A_one n).2.mul hP.hasDerivAt).deriv, (A_one n).1]
  simp

end
end Jha
