import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
The correction of the product in Lemma 3.1 of Maity, Saikia and Talukdar.
All products use the same cutoff, with no restriction on coefficient degree.
-/
namespace MST87
noncomputable section
open PowerSeries

abbrev PS := PowerSeries ℤ

def f (N d : ℕ) : PS := ∏ j ∈ Finset.range N, (1 - X ^ (d*(j+1)))

def J (N : ℕ) : PS :=
  f N 2 ^ 8 * f N 3 ^ 3 * f N 12 *
    invOfUnit (f N 1 ^ 9 * f N 4 * f N 6 ^ 3) 1

def A (N : ℕ) : PS :=
  f N 1 ^ 503 * f N 3 ^ 3 * f N 12 *
    invOfUnit (f N 2 ^ 248 * f N 4 * f N 6 ^ 3) 1

private lemma f_const (N d : ℕ) (hd : d ≠ 0) : constantCoeff (f N d) = 1 := by
  simp [f, map_prod, hd]

private lemma coeff512_aux (n : ℕ) {a b : PS} (h : (512 : PS) ∣ a - b) :
    coeff n a ≡ coeff n b [ZMOD 512] :=
  Int.ModEq.symm (Int.modEq_iff_dvd.mpr (h.elim fun y hy =>
    ⟨coeff n y, by rw [← map_sub, hy, ← coeff_C_mul, map_ofNat]⟩))

private lemma twice_sum {a b : PS} (h : (2 : PS) ∣ a - b) : (2 : PS) ∣ a + b :=
  (show a + b = (a-b) + 2*b by ring) ▸ (dvd_add h (dvd_mul_right 2 b))

private lemma lift_two {a b : PS} (h : (2 : PS) ∣ a - b) (k : ℕ) :
    (2 : PS) ^ (k+1) ∣ a ^ (2^k) - b ^ (2^k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ', pow_succ (2 : ℕ), pow_mul, pow_mul, sq_sub_sq]
    exact mul_dvd_mul (twice_sum ((dvd_pow_self 2 (Nat.succ_ne_zero k)).trans ih)) ih

private lemma step_two (x y z : PS) (h : (2 : PS) ∣ x^2-y) :
    (2 : PS) ∣ (x * (1 - z))^2 - y * (1 - z^2) :=
  (show (x*(1-z))^2 - y*(1-z^2) = (x^2-y)*(1-z^2) + 2*(x^2*z*(z-1)) by ring) ▸
    (dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_right 2 _))

theorem f_two (N : ℕ) : (2 : PS) ∣ f N 1 ^ 2 - f N 2 := by
  induction N with
  | zero => simp [f]
  | succ N ih =>
    simpa only [f, Finset.prod_range_succ, one_mul, Nat.mul_comm 2 (N+1),
      pow_mul (X : PS) (N+1) 2] using step_two (f N 1) (f N 2) (X^(N+1)) ih

theorem f_lift (N : ℕ) : (512 : PS) ∣ f N 1 ^ 512 - f N 2 ^ 256 := by
  simpa only [← pow_mul, show 2*2^8=(512 : ℕ) by decide, show 2^8=(256 : ℕ) by decide,
    show (2 : PS)^(8+1) = 512 by norm_num] using lift_two (f_two N) 8

private lemma div_clear (a b : PS) (h : constantCoeff b = 1) :
    a * invOfUnit b 1 * b = a := by
  rw [mul_assoc, mul_comm (invOfUnit b 1), mul_invOfUnit b 1 h, mul_one]

theorem J_clear (N : ℕ) :
    J N * (f N 1 ^ 9 * f N 4 * f N 6 ^ 3) = f N 2 ^ 8 * f N 3 ^ 3 * f N 12 :=
  div_clear _ _ (by simp [f_const])

theorem A_clear (N : ℕ) :
    A N * (f N 2 ^ 248 * f N 4 * f N 6 ^ 3) = f N 1 ^ 503 * f N 3 ^ 3 * f N 12 :=
  div_clear _ _ (by simp [f_const])

private lemma remove_den {a b : PS} (hb : constantCoeff b = 1)
    (h : (512 : PS) ∣ a * b) : (512 : PS) ∣ a := by
  simpa only [mul_assoc, mul_invOfUnit b 1 hb, mul_one] using
    dvd_mul_of_dvd_left h (invOfUnit b 1)

private def denominator (N : ℕ) := f N 1 ^ 9 * f N 2 ^ 248 * f N 4 * f N 6 ^ 3

private lemma cleared (N : ℕ) :
    (A N - J N) * denominator N =
      (f N 1 ^ 512 - f N 2 ^ 256) * (f N 3 ^ 3 * f N 12) :=
  calc
    _ = A N * (f N 2 ^ 248 * f N 4 * f N 6 ^ 3) * f N 1 ^ 9 -
        J N * (f N 1 ^ 9 * f N 4 * f N 6 ^ 3) * f N 2 ^ 248 := by
      simp only [denominator, sub_mul, mul_assoc, mul_left_comm, mul_comm]
    _ = _ := by
      rw [A_clear, J_clear]
      ring

theorem correction_dvd (N : ℕ) : (512 : PS) ∣ A N - J N :=
  remove_den (b := denominator N) (by simp [denominator, f_const])
    (by
      rw [cleared]
      exact dvd_mul_of_dvd_left (f_lift N) _)

theorem correction (N n : ℕ) :
    coeff n (A N) ≡ coeff n (J N) [ZMOD 512] :=
  coeff512_aux n (correction_dvd N)

/-- The 256th power of the correction factor is congruent to one. -/
theorem factor (N n : ℕ) :
    coeff n ((f N 1 ^ 2 * invOfUnit (f N 2) 1)^256) ≡ coeff n (1 : PS) [ZMOD 512] :=
  coeff512_aux n (remove_den (b := f N 2 ^ 256) (by simp [f_const]) (by
    rw [sub_mul, ← mul_pow, div_clear _ _ (f_const N 2 (by decide)), one_mul, ← pow_mul]
    exact f_lift N))

end
end MST87
