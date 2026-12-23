import KS.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.ArithmeticFunction

namespace KS
open Finset
theorem sum_diag {α : Type*} (s : Finset α) (f : α → α → ℤ) (h : ∀ i j, f i j = f j i) :
    2 ∣ ((∑ i ∈ s, ∑ j ∈ s, f i j) - ∑ i ∈ s, f i i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [sum_insert ha, sum_add_distrib]
    have e : (∑ i ∈ s, f i a) = ∑ i ∈ s, f a i := sum_congr rfl fun i _ => h i a
    omega

private lemma divpairs (n : ℕ) (hn : 0 < n) (f : ℕ → ℤ) :
    (∑ i ∈ n.divisors, f i) =
    (∑ i ∈ n.divisors, if i < n/i then (f i + f (n/i)) else 0) +
    ∑ i ∈ n.divisors, if i^2=n then f i else 0 := by
  have h := Nat.sum_div_divisors n (fun i => if n/i < i then f i else 0)
  have e : (∑ i ∈ n.divisors, if i < n/i then f (n/i) else 0) =
    (∑ i ∈ n.divisors, if n/i < i then f i else 0) := by
    rw [← h]
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.div_div_self (Nat.mem_divisors.mp hi).1 hn.ne']
  simp only [ite_add_zero, sum_add_distrib]
  rw [e, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hpos := Nat.pos_of_mem_divisors hi
  have hdiv := Nat.mul_div_cancel' (Nat.mem_divisors.mp hi).1
  have he : i^2=n ↔ i = n/i := by
    rw [pow_two]
    exact ⟨fun hsq => Nat.eq_of_mul_eq_mul_left hpos (hsq.trans hdiv.symm),
      fun heq => (congrArg (i*·) heq).trans hdiv⟩
  simp only [he]
  split_ifs <;> omega

lemma tau_sq (n : ℕ) : 2 ∣ (tau n - sq n) := by
  by_cases hn : n = 0
  · simp [hn, tau, sq]
  have diag : (∑ i ∈ n.divisors, if i^2=n then (1:ℤ) else 0) = sq n := by
    unfold sq
    split
    next h =>
      have hm : n.sqrt ∈ n.divisors := Nat.mem_divisors.mpr ⟨⟨n.sqrt, by rw [← pow_two, h.2]⟩, hn⟩
      rw [sum_eq_single_of_mem _ hm, if_pos h.2]
      exact fun i _ hi => if_neg fun hsq => hi (by rw [← hsq, Nat.sqrt_eq'])
    next h =>
      apply sum_eq_zero
      exact fun i _ => if_neg fun hsq => h ⟨Nat.pos_of_ne_zero hn, by rw [← hsq,Nat.sqrt_eq']⟩
  have h := divpairs n (Nat.pos_of_ne_zero hn) (fun _ => 1)
  rw [diag] at h
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  rw [tau, h, add_sub_cancel_right]
  apply dvd_sum
  intro i _
  split <;> norm_num

lemma tau_mul_pow_two (a m : ℕ) (hm : m%2=1) :
    tau (2^a*m) = ((a:ℤ)+1)*tau m := by
  have hp := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hm)).pow_left a
  have e := (ArithmeticFunction.isMultiplicative_sigma (k:=0)).map_mul_of_coprime hp
  rw [ArithmeticFunction.sigma_zero_apply_prime_pow Nat.prime_two,
      ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply] at e
  simp only [tau, e, Nat.cast_mul, Nat.cast_add, Nat.cast_one]

lemma tau_mul4 (m : ℕ) (hm : m%2=1) : tau (4*m)=3*tau m := by
  simpa using tau_mul_pow_two 2 m hm

lemma sigma_mul4 (m : ℕ) (hm : m%2=1) : sigma (4*m)=7*sigma m := by
  have hp : (4 : ℕ).Coprime m := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hm)).pow_left 2
  have e := (ArithmeticFunction.isMultiplicative_sigma (k:=1)).map_mul_of_coprime hp
  have e4 : ArithmeticFunction.sigma 1 4 = 7 := by
    change ArithmeticFunction.sigma 1 (2^2) = _
    rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
    norm_num [sum_range_succ]
  rw [e4, ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply] at e
  simpa only [sigma, Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] using congrArg Nat.cast (α:=ℕ) (β:=ℤ) e

lemma sigma_even {m : ℕ} (hm : m%2=1) (h : 2∣tau m) : 2∣sigma m := by
  have hd : 2 ∣ (sigma m - tau m) := by
    have he : tau m = ∑ _i ∈ m.divisors, (1:ℤ) := by simp [tau]
    rw [sigma,he,← sum_sub_distrib]
    refine dvd_sum fun i hi => ?_
    have e := congrArg (fun t : ℕ => t % 2) (Nat.mul_div_cancel' (Nat.mem_divisors.mp hi).1)
    change i * (m / i) % 2 = _ at e
    rw [Nat.mul_mod] at e
    by_cases h : i % 2 = 0
    · simp [h,hm] at e
    · omega
  omega

lemma mix_sq_mod8 (i : ℕ) : (i^2)%8 = 0 ∨ (i^2)%8 = 1 ∨ (i^2)%8 = 4 := by
  rw [pow_two, Nat.mul_mod]
  have h : i%8<8 := Nat.mod_lt _ (by decide)
  interval_cases i%8 <;> decide

lemma sigma_mod4 {m : ℕ} (hm : m%8=5) : 4 ∣ (sigma m - tau m) := by
  have hn : 0 < m := by omega
  have he : tau m = ∑ _i ∈ m.divisors, (1:ℤ) := by simp [tau]
  rw [sigma,he,← sum_sub_distrib,divpairs _ hn]
  apply dvd_add
  · refine dvd_sum fun i hi => ?_
    have e := congrArg (fun t : ℕ => t % 4) (Nat.mul_div_cancel' (Nat.mem_divisors.mp hi).1)
    change i * (m / i) % 4 = m % 4 at e
    rw [Nat.mul_mod] at e
    have h : i%4<4 := Nat.mod_lt _ (by decide)
    split
    · rcases (show i%4=0 ∨ i%4=1 ∨ i%4=2 ∨ i%4=3 by omega) with h'|h'|h'|h' <;> rw [h'] at e <;> omega
    · exact dvd_zero _
  · refine dvd_sum fun i _ => ?_
    have h := mix_sq_mod8 i
    rw [if_neg (show ¬ i^2 = m by omega)]
    exact dvd_zero _

end KS
