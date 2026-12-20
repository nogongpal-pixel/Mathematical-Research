import Jha.Defs

/-! The factorial normalization of the boundary term. -/

namespace Jha
noncomputable section

def B (n : ℕ) : ℂ :=
  (-1:ℂ)^n * (n.factorial : ℂ)^5 * (3*n+1).factorial /
    (((n:ℂ)+1)^5 * ((2*n).factorial : ℂ)^4)

private lemma factorial_ne (n : ℕ) : (n.factorial : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

private lemma choose_eq {i j k : ℕ} (h : k = i + j) :
    (k.choose j : ℂ) = (k.factorial : ℂ) / ((i.factorial : ℂ) * j.factorial) := by
  apply (eq_div_iff (mul_ne_zero (factorial_ne i) (factorial_ne j))).mpr
  rw [h, ← mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul, Nat.add_choose_mul_factorial_mul_factorial]

lemma B_boundary (n : ℕ) :
    B n * (-P (n+1) 0 / D n) = (T n : ℂ) / 6 := by
  simp only [B, P, D, T, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, zero_add]
  push_cast
  rw [choose_eq (show 3*(n+1) = 2*(n+1)+(n+1) from by omega),
    choose_eq (show 2*(n+1) = n+1+(n+1) from by omega),
    show 3*(n+1) = 3*n+1+1+1 from by omega, show 2*(n+1) = 2*n+1+1 from by omega,
    Nat.factorial_succ (3*n+1+1), Nat.factorial_succ (3*n+1),
    Nat.factorial_succ (2*n+1), Nat.factorial_succ (2*n), Nat.factorial_succ n, Q, pow_succ (-1:ℂ) n]
  push_cast
  rw [show (3:ℂ)*n+1+1+1 = 3*(n+1) by ring, show (3:ℂ)*n+1+1 = 3*n+2 by ring,
    show (2:ℂ)*n+1+1 = 2*(n+1) by ring, show (4:ℂ)*n+2 = 2*(2*n+1) by ring,
    show (2:ℂ)*(n+1)-1 = 2*n+1 by ring, show (3:ℂ)*(n+1)-1 = 3*n+2 by ring]
  field_simp [factorial_ne,
    show (n:ℂ)+1 ≠ 0 from by exact_mod_cast Nat.succ_ne_zero n,
    show (2:ℂ)*n+1 ≠ 0 from by exact_mod_cast Nat.succ_ne_zero (2*n),
    show (n:ℂ)*3+2 ≠ 0 from by exact_mod_cast (show n*3+2 ≠ 0 from by omega),
    show (3:ℂ)*n+2 ≠ 0 from by exact_mod_cast (show 3*n+2 ≠ 0 from by omega)]
  rw [mul_assoc _ (2:ℂ) 3, show (2:ℂ)*3 = 6 by norm_num]

end
end Jha
