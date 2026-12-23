import MST87.Base
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
namespace MST87
open PowerSeries
noncomputable section
open scoped Classical
abbrev negq := PowerSeries.rescale (-1:ℤ)

lemma fsucc (n d : ℕ) : f (n+1) d = f n d * (1-X^(d*(n+1))) := Finset.prod_range_succ _ _

theorem ff_twist (n : ℕ) : f (2*n) 1 * negq (f (2*n) 1) * f n 4 =
    f (2*n) 2 * f n 2 ^ 2 := by
  induction n with
  | zero => simp [f]
  | succ n ih =>
    simp only [show 2*(n+1) = 2*n+1+1 by omega, fsucc, one_mul,
      map_mul, map_sub, map_one, map_pow, rescale_neg_one_X, pow_succ (-X : PS) (2*n+1), pow_succ (-X : PS) (2*n), pow_mul (-X : PS) 2, neg_sq]
    linear_combination (1-(X:PS)^(2*(2*n+1)))*(1-X^(4*(n+1)))*(1-X^(2*(n+1)))^2 * ih

theorem cn2 (n : ℕ) (a : PS) : coeff n (2*a) = 2 * coeff n a := by
  rw [two_mul, map_add, two_mul]

theorem even_split (n : ℕ) :
    ((1:ℤ) + (-1:ℤ)^n) * (if ∃ m : ℕ, n = (m+1)^2 then (1:ℤ) else 0) =
      2 * (if ∃ m : ℕ, n = 4*(m+1)^2 then 1 else 0) := by
  have e : (∃ m : ℕ, n = 4*(m+1)^2) ↔ (∃ m : ℕ, n = (m+1)^2) ∧ Even n := by
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨⟨2*m+1, by ring⟩, ⟨2*(m+1)^2, by ring⟩⟩
    · rintro ⟨⟨m,rfl⟩, h⟩
      obtain ⟨k, hk⟩ := (Nat.even_pow.mp h).1
      exact ⟨k-1, by rw [show k-1+1=k by omega, hk]; ring⟩
  rcases Nat.even_or_odd n with hn|hn
  · simp [e,hn,hn.neg_one_pow]
  · simp [e,hn,hn.neg_one_pow]

theorem odd_split (n : ℕ) :
    ((1:ℤ) - (-1:ℤ)^(n+1)) * (if ∃ m : ℕ, n+1 = (m+1)^2 then (1:ℤ) else 0) =
      2 * (if ∃ m : ℕ, n = 8*(m*(m+1)/2) then 1 else 0) := by
  have a (m : ℕ) : 8*(m*(m+1)/2)+1 = (2*m+1)^2 := by
    have h : 2 ∣ m*(m+1) := by
      rcases (show 2 ∣ m ∨ 2 ∣ m+1 by omega) with h|h
      · exact dvd_mul_of_dvd_left h _
      · exact dvd_mul_of_dvd_right h _
    rw [show (8:ℕ)=4*2 by rfl, mul_assoc, Nat.mul_div_cancel' h]
    ring
  have e : (∃ m : ℕ, n = 8*(m*(m+1)/2)) ↔ (∃ m : ℕ, n+1 = (m+1)^2) ∧ Odd (n+1) := by
    constructor
    · rintro ⟨m,rfl⟩
      rw [a]
      exact ⟨⟨2*m,rfl⟩,(show Odd (2*m+1) from ⟨m,rfl⟩).pow⟩
    · rintro ⟨⟨m,hm⟩,ho⟩
      rw [hm] at ho
      obtain ⟨k, hk⟩ := (Nat.odd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp ho
      exact ⟨k,Nat.succ.inj (hm.trans (by rw [Nat.succ_eq_add_one, a,hk]))⟩
  rcases Nat.even_or_odd (n+1) with hn|hn
  · simp [e,hn,hn.neg_one_pow]
  · simp [e,hn,hn.neg_one_pow]

theorem theta_twist : negq (theta 1) = phi 1 := by
  ext n
  simp only [theta, phi, map_add, map_one, map_mul, map_ofNat, cn2,
    negq, coeff_rescale, coeff_mk, one_mul, Nat.div_one]
  split_ifs <;> simp [← pow_two, ← pow_mul, mul_comm n 2, pow_mul (-1:ℤ) 2]

theorem theta_even : phi 1 + theta 1 = 2 * phi 4 := by
  ext n
  simp only [theta, phi, map_add, cn2, coeff_mk, one_mul, Nat.div_one]
  have h := even_split n
  split_ifs at h ⊢ <;> simp at h <;> omega

theorem theta_odd : phi 1 - theta 1 = 4 * (X:PS) * psi 8 := by
  ext n
  rw [mul_assoc, show (4:PS) = 2*2 by norm_num, mul_assoc, cn2, cn2]
  cases n with
  | zero => simp [phi,theta, coeff_zero_X_mul]
  | succ n =>
    have h := odd_split n
    simp only [phi,theta,map_sub,map_add,cn2,coeff_succ_X_mul,psi,coeff_mk,one_mul,Nat.div_one]
    split_ifs at h ⊢ <;> simp at h <;> omega

@[simp] theorem cc_F (d : ℕ) : constantCoeff (F d) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, F, coeff_mk]
  simp [f]

@[simp] theorem cc_psi (d : ℕ) : constantCoeff (psi d) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, psi, coeff_mk]
  exact if_pos ⟨0,by simp⟩

end
end MST87
