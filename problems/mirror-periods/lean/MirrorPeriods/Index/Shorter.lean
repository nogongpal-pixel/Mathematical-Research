module

public import MirrorPeriods.Index.Product

/-!
# A smaller multiple of the common divisor from two preceding stages
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {v p q : State} {x c d w : ℤ}

def small (c x w : ℤ) (p q : State) : ℤ :=
  (x-1)^2 * q.g + c*q.P*((x-1)^2*((next x-1)*x*extra p.t x+(x-1)) - w)

theorem two_steps (hv : v = step p x) (hp : p = step q (next x)) :
    q.P * v.g = v.P * q.g - q.P*((next x-1)*x*extra p.t x+(x-1)) := by
  rw [hv, hp, step, step]
  ring

theorem small_eq (hv : v = step p x) (hp : p = step q (next x)) :
    small c x w p q = (c*v.P+1)*((x-1)^2*q.g) - c*q.P*((x-1)^2*v.g+w) := by
  unfold small
  linear_combination c*(x-1)^2*two_steps hv hp

theorem recover_divisor {a k b : ℤ} (hd : d ∣ c*b + 1) (hk : k ∣ c)
    (hm : d ∣ k*a) : d ∣ a := by
  obtain ⟨t, rfl⟩ := hk
  have h := Int.dvd_sub (dvd_mul_of_dvd_left hd a) (dvd_mul_of_dvd_right hm (t*b))
  ring_nf at h
  exact h

theorem short_dvd (hv : v = step p x) (hp : p = step q (next x))
    (hw : (next x-1)*p.g*p.t-1 = p.P*w)
    (hd : d ∣ c*v.P + 1) (hm : d ∣ (x-1)*v.g*v.t-1) :
    d ∣ small c x w p q := by
  rw [small_eq hv hp]
  refine Int.dvd_sub (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_right ?_ _)
  rw [mul_comm c] at hd
  apply recover_divisor hd dvd_rfl
  rw [hv, ← transfer hw, ← hv]
  exact dvd_mul_of_dvd_right hm _

def startX (n : ℕ) := syl (row n).start
def data (n : ℕ) := exactState (row n).start (count n)

theorem read_exponents (n : ℕ) : readWord (exponents n) = data n := read_word _ _

theorem E_formula (n : ℕ) :
    (row n).den * E n = (row n).mult * (data n).P + 1 := by
  rw [← read_exponents, integral, readWord]

theorem m_formula (n : ℕ) :
    mPrime n = (row n).den * E n * (data n).g +
      ((row n).den-1) * ((startX n-1)*(data n).g*(data n).t-1) := by
  rw [mPrime, E, read_exponents, Row.m, Row.b, startX]
  rcases row_cases n with h | h <;> rw [h]
  all_goals simp only [odd, even, syl, next]
  all_goals ring

theorem divides_prod (n : ℕ) : (defect n : ℤ) ∣ (row n).mult * (data n).P + 1 := by
  rw [← E_formula]
  exact dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _

theorem divides_alt (n : ℕ) :
    (defect n : ℤ) ∣ (startX n-1)*(data n).g*(data n).t-1 := by
  have hic : (row n).den-1 ∣ (row n).mult := by
    rcases row_cases n with h | h <;> rw [h] <;> decide
  apply recover_divisor (divides_prod n) hic
  rw [eq_sub_of_add_eq' (m_formula n).symm]
  exact Int.dvd_sub (Int.gcd_dvd_left _ _) (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _) _)

end MirrorPeriods.Index
