import ACKO.Base
/-!
Two telescoping identities with the same denominator. In each row the third
entry vanishes at s = 0 and otherwise has index s - 1 in the next row.
-/
namespace ACKO
open KS KS.Jacobi PowerSeries Finset
noncomputable section
namespace Step

def common (h s : ℕ) : Series :=
  q^(3*s) * plusProd (h+2*s-1) * evenInv (h+s+1) * evenInv s

def back (h s : ℕ) : Series := (1-q^(2*s)) * common h s

def backD (h s : ℕ) : Series :=
  q^h * q^h * (1-q^(h+2)) * (1+q^(h+2*s)) * geo (h+2*s) * back h s

lemma invStep (j : ℕ) : (1-q^(2*(j+1))) * evenInv (j+1) = evenInv j := by
  simp only [evenInv, prod_range_succ]
  rw [mul_left_comm, geo_mul (by omega), mul_one]

lemma row (h s : ℕ) :
    U h s = (1 - q^2 * (q^h)^2 * (q^s)^2) * common h s := by
  rw [show q^2 * (q^h)^2 * (q^s)^2 = q^(2*(h+s+1)) by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    omega]
  unfold U common
  rw [← mul_assoc (1 - _), mul_left_comm (1 - _), invStep]

lemma nextRow (h s : ℕ) (hh : 0 < h) :
    U (h+1) s = (1 + q^h * (q^s)^2) * common h s := by
  unfold U common plusProd
  rw [show h+1+2*s-1 = (h+2*s-1)+1 by omega, prod_range_succ,
    show h+2*s-1+1 = h+2*s by omega, show h+1+s = h+s+1 by omega]
  rw [pow_add q h (2*s), Nat.mul_comm 2 s, pow_mul q s 2]
  ac_rfl

lemma backSucc (h s : ℕ) : back h (s+1) = q^3 * U (h+2) s := by
  unfold back common U
  rw [mul_left_comm (1 - _), invStep, show h+2*(s+1)-1 = h+2+2*s-1 by omega,
    show h+(s+1)+1 = h+2+s by omega, show 3*(s+1) = 3+3*s by omega, pow_add]
  simp only [mul_assoc]

lemma backDSucc (h s : ℕ) : backD h (s+1) = q^(h+1) * term (h+2) s := by
  simp only [backD, backSucc, term, show h+2*(s+1) = h+2+2*s by omega,
    pow_add q h 2, pow_add q h 1]
  ring

lemma yRow (h s : ℕ) (hh : 0 < h) :
    (1+q^h) * U h s - (1-q^2*(q^h)^2) * U (h+1) s =
      q^h * (1+q^(h+2)) * back h s := by
  rw [row h s, nextRow h s hh, back, pow_add q h 2, Nat.mul_comm 2 s, pow_mul q s 2]
  ring

lemma dRow (h s : ℕ) (hh : 0 < h) :
    term h s + backD h s = q^h * (1-(q^(h+1))^2) * U (h+1) s := by
  unfold term backD
  rw [row h s, back, nextRow h s hh]
  conv => rhs; rw [← mul_one (q^h * _ * _)]; arg 2; rw [← geo_mul (show 0 < h+2*s by omega)]
  simp only [pow_add q h, Nat.mul_comm 2 s, pow_mul q s 2]
  ring

lemma ySum (h N : ℕ) (hh : 0 < h) :
    (1+q^h)*Y h (N+1) - (1-q^2*(q^h)^2)*Y (h+1) (N+1) =
      q^(h+3)*(1+q^(h+2))*Y (h+2) N := by
  unfold Y
  rw [mul_sum, mul_sum, ← Finset.sum_sub_distrib]
  simp only [yRow h _ hh, ← mul_sum]
  rw [sum_range_succ' (back h)]
  rw [show back h 0 = 0 by simp [back], add_zero, pow_add q h 3]
  simp only [backSucc, ← mul_sum]
  ring

lemma dSum (h N : ℕ) (hh : 0 < h) :
    D h (N+1) + q^(h+1)*D (h+2) N =
      q^h*(1-(q^(h+1))^2)*Y (h+1) (N+1) := by
  have aux : (∑ s ∈ range (N+1), backD h s) = q^(h+1)*D (h+2) N := by
    rw [sum_range_succ' (backD h), show backD h 0 = 0 by simp [backD, back], add_zero]
    simp only [backDSucc, ← mul_sum, D]
  rw [← aux, D, ← sum_add_distrib, Y, mul_sum]
  exact sum_congr rfl fun s _ => dRow h s hh

end Step
end
end ACKO
