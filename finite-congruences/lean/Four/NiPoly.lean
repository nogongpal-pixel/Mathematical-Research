import Four.Ni
import Four.Watson
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Coprime.Lemmas

/-! Ni's double sum in ℚ[X]/(Φₙ²), and divisibility after clearing its denominators. -/
namespace Four.Ni

open Finset
open Polynomial (cyclotomic X)
open scoped Polynomial

/-- The quotient by the *square* of Φ₂ₘ₊₁. -/
abbrev CQuot (m : ℕ) := AdjoinRoot ((cyclotomic (2*m+1) ℚ)^2)

/-- The class of X. -/
noncomputable def ind (m : ℕ) : CQuot m := AdjoinRoot.root _

lemma ind_square_zero (m : ℕ) : (1-ind m*(ind m^2)^m)^2 = 0 := by
  have h := AdjoinRoot.mk_eq_zero.mpr
    (pow_dvd_pow_of_dvd (Polynomial.cyclotomic.dvd_X_pow_sub_one (2*m+1) ℚ) 2)
  rw [map_pow, map_sub, map_pow, map_one, AdjoinRoot.mk_X, pow_succ' _ (2*m), pow_mul _ 2 m] at h
  rw [← neg_sub, neg_sq]
  exact h

private lemma ind_factor_unit {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) :
    IsUnit (1-(ind m^2)^k) ∧ IsUnit (1+(ind m^2)^k) := by
  have hnd : ¬ (2*m+1) ∣ (4*k) := by
    rintro ⟨a, ha⟩
    have h : a < 2 := Nat.lt_of_mul_lt_mul_left
      (show (2*m+1)*a < (2*m+1)*2 by rw [← ha]; omega)
    rcases show a = 0 ∨ a = 1 by omega with rfl|rfl <;> simp at ha <;> omega
  have hc : IsCoprime (cyclotomic (2*m+1) ℚ) (X^(4*k)-1) := by
    rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one (show 0 < 4*k by omega)]
    apply IsCoprime.prod_right
    intro i hi
    apply Polynomial.cyclotomic.isCoprime_rat
    rintro rfl
    exact hnd (Nat.dvd_of_mem_divisors hi)
  obtain ⟨a,b,h⟩ := hc.pow_left (m := 2)
  have he := congrArg (AdjoinRoot.mk (cyclotomic (2*m+1) ℚ ^ 2)) h
  rw [map_add, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add, map_mul,
    map_sub, map_pow, map_one, AdjoinRoot.mk_X] at he
  have hu : IsUnit (ind m^(4*k)-1) := isUnit_of_mul_eq_one_right _ _ he
  rw [← IsUnit.mul_iff, show (1-(ind m^2)^k)*(1+(ind m^2)^k) = -(ind m^(4*k)-1) by
    rw [show 4*k = 2*k*2 by omega, pow_mul (ind m) (2*k), pow_mul (ind m) 2]
    ring]
  exact hu.neg

lemma denominator_units (m : ℕ) (j : ℕ) (hj : j ≤ m) :
    IsUnit (poch (ind m^2) (ind m^2) j) ∧ IsUnit (poch (ind m^2) (-(ind m^2)) j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨ha, hb⟩ := ih (by omega)
    obtain ⟨hc, hd⟩ := ind_factor_unit (Nat.succ_pos _) hj
    rw [poch_succ, poch_succ, neg_mul, sub_neg_eq_add, ← pow_succ']
    exact ⟨ha.mul hc, hb.mul hd⟩

/-- Ni's Conjecture 3.1, with n = 2m+1 and m odd, in the quotient by Φₙ². -/
theorem ni_conjecture {m : ℕ} (ho : Odd m) :
    let q := ind m
    doubleSum q (q^2) (fun j => Ring.inverse (poch (q^2) (q^2) j))
      (fun j => Ring.inverse (poch (q^2) (-(q^2)) j)) m = 0 := by
  let q := ind m
  let x := q*(2-q*(q^2)^m)
  have hs := ind_square_zero m
  have hx : x*(q^2)^m = 1 := by
    unfold x q
    linear_combination -hs
  have hu (j : ℕ) (hj : j ≤ m) := Ring.mul_inverse_cancel _ (denominator_units m j hj).1
  have hv (j : ℕ) (hj : j ≤ m) := Ring.mul_inverse_cancel _ (denominator_units m j hj).2
  exact ni q (q^2) x _ _ m rfl hx hs hu (watson_odd _ x _ _ m ho hx hu hv)

variable {R : Type*} [CommRing R]

/-- Remaining factors after the first j are removed from the length-m product. -/
def tailprod (Q a : R) (m j : ℕ) : R := poch Q (a*Q^j) (m-j)

lemma poch_mul_tailprod (Q a : R) {m j : ℕ} (hj : j ≤ m) :
    poch Q a j * tailprod Q a m j = poch Q a m := by
  unfold tailprod poch
  conv => rhs; rw [← Nat.add_sub_of_le hj, prod_range_add]
  simp only [pow_add, mul_assoc]

/-- Ni's numerator over the common denominator (Q;Q)ₘ⁴(−Q;Q)ₘ. -/
def cleared (q : R) (m : ℕ) : R :=
  doubleSum q (q^2) (tailprod (q^2) (q^2) m) (tailprod (q^2) (-(q^2)) m) m

private lemma tailprod_eq (Q a : R) {m j : ℕ} (hj : j ≤ m) (u : R)
    (hu : poch Q a j * u = 1) : tailprod Q a m j = poch Q a m * u := by
  rw [← poch_mul_tailprod Q a hj, mul_comm (poch _ _ j), mul_assoc, hu, mul_one]

lemma cleared_eq (q : R) (m : ℕ) (u v : ℕ → R)
    (hu : ∀ j ≤ m, poch (q^2) (q^2) j * u j = 1)
    (hv : ∀ j ≤ m, poch (q^2) (-(q^2)) j * v j = 1) :
    cleared q m = poch (q^2) (q^2) m ^ 4 * poch (q^2) (-(q^2)) m *
      doubleSum q (q^2) u v m := by
  rw [cleared, doubleSum, doubleSum, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [tailprod_eq _ _ hi' _ (hu i hi'), tailprod_eq _ _ hj' _ (hu j hj'),
    tailprod_eq _ _ hj' _ (hv j hj')]
  ring

/-- The numerator obtained by clearing denominators is divisible by Φₙ². -/
theorem ni_divides {m : ℕ} (ho : Odd m) :
    cyclotomic (2*m+1) ℚ ^ 2 ∣ cleared (X : ℚ[X]) m := by
  have hu (j : ℕ) (hj : j ≤ m) := Ring.mul_inverse_cancel _ (denominator_units m j hj).1
  have hv (j : ℕ) (hj : j ≤ m) := Ring.mul_inverse_cancel _ (denominator_units m j hj).2
  apply AdjoinRoot.mk_eq_zero.mp
  calc
    _ = cleared (ind m) m := by
      simp only [cleared, doubleSum, tailprod, poch, map_mul, map_pow, map_sum, map_sub,
        map_neg, map_one, map_prod, AdjoinRoot.mk_X, ind]
    _ = 0 := by
      rw [cleared_eq _ m _ _ hu hv, ni_conjecture ho, mul_zero]

/-- Monicity permits the result to descend to integer coefficients. -/
theorem ni_divides_int {m : ℕ} (ho : Odd m) :
    cyclotomic (2*m+1) ℤ ^ 2 ∣ cleared (X : ℤ[X]) m := by
  have hmap : Polynomial.map (Int.castRingHom ℚ) (cleared (X : ℤ[X]) m) =
      cleared (X : ℚ[X]) m := by
    simp only [cleared, doubleSum, tailprod, poch, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_sum, Polynomial.map_sub, Polynomial.map_neg, Polynomial.map_one,
      Polynomial.map_prod, Polynomial.map_X]
  rw [← Polynomial.map_dvd_map (Int.castRingHom ℚ) Int.cast_injective
    ((Polynomial.cyclotomic.monic _ ℤ).pow 2), hmap, Polynomial.map_pow,
    Polynomial.map_cyclotomic_int]
  exact ni_divides ho

/-- Ni, Conjecture 3.1, for every n ≡ 3 (mod 4), with denominators cleared. -/
theorem ni_3_1 {n : ℕ} (hn : n % 4 = 3) :
    cyclotomic n ℤ ^ 2 ∣ cleared (X : ℤ[X]) ((n-1)/2) := by
  have ho : Odd ((n-1)/2) := ⟨n/4, by omega⟩
  have h := ni_divides_int ho
  rwa [show 2*((n-1)/2)+1 = n by omega] at h

end Four.Ni
