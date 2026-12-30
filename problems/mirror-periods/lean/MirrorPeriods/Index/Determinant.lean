module

public import MirrorPeriods.Index.Tail

/-!
# The closing exponent and determinant of the loop
-/

@[expose] public section
namespace MirrorPeriods.Index

/-- Last loop exponent, alternating sum as in Esser–Totaro, §7. -/
def vPrime (n : ℕ) := multiplier n ^ 2 * B (exponents n).reverse +
  (startX n-1)*T (exponents n)-1

def U (n : ℕ) := multiplier n * (data n).P + (row n).den*(data n).t

theorem multiplier_pos (n : ℕ) : 0 < multiplier n := by
  rcases row_cases n with h | h <;> rw [multiplier, h] <;> decide

theorem U_pos (n : ℕ) : 0 < U n := by
  have hb := bounds (row n).start (count n)
  have hd : 0 < (row n).den := by rcases row_cases n with h | h <;> rw [h] <;> decide
  exact add_pos (mul_pos (multiplier_pos n) hb.P) (mul_pos hd hb.t)

theorem b_U (n : ℕ) : (row n).den * bPrime n = 1 + multiplier n ^ 2 * U n := by
  rw [integral_b, U, ← read_exponents, readWord, multiplier]
  rcases row_cases n with hr | hr <;> rw [hr]
  all_goals simp only [odd, even]
  all_goals ring

theorem start_identity (n : ℕ) : startX n - 1 = multiplier n * (row n).den := by
  rcases row_cases n with h | h <;> rw [startX, multiplier, h] <;> decide

theorem P_v (n : ℕ) : (data n).P * vPrime n = multiplier n * U n * (data n).g - 1 := by
  have hw : (startX n-1)*(data n).g*(data n).t-1 =
      (data n).P*w (startX n) (exponents n) := product_w _ _
  have hg : B (exponents n).reverse = (data n).g := congrArg State.g (read_exponents n)
  rw [vPrime, U, hg]
  rw [w] at hw
  rw [start_identity] at hw ⊢
  linear_combination -hw

theorem E_U (n : ℕ) : E n * U n = (data n).t +
    multiplier n * (data n).P * bPrime n := by
  have hb : bPrime n = E n + multiplier n ^ 2 * (data n).t := by
    rw [bPrime, E, Row.b, read_exponents, multiplier]
    rcases row_cases n with h | h <;> rw [h] <;> rfl
  have hc : (row n).mult = multiplier n ^ 3 := by
    rcases row_cases n with h | h <;> rw [multiplier, h] <;> decide
  have he := E_formula n
  rw [hc] at he
  rw [U, hb]
  linear_combination (data n).t * he

theorem m_loop (n : ℕ) :
    mPrime n = (row n).den * bPrime n * (data n).g - multiplier n := by
  rw [mPrime, Row.m, bPrime, read_exponents, multiplier]
  ring

theorem determinant (n : ℕ) :
    1 + (data n).P * (row n).den * bPrime n * vPrime n =
      multiplier n * U n * mPrime n := by
  rw [m_loop]
  linear_combination (row n).den * bPrime n * P_v n - b_U n

end MirrorPeriods.Index
