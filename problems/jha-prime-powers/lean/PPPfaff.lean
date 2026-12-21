/- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Adapted from TauCeti/RingTheory/Polynomial/Pochhammer.lean (TauCetiProject/TauCeti 8da081f3)
and PaperLib/Analysis/SpecialFunctions/Hypergeometric/Balanced.lean (google-deepmind/formal-papers
7f255308), under the Apache License 2.0. Adapted to the rational centre products on Lean 4.24. -/
import PPCenter
import Mathlib.RingTheory.Binomial
import Mathlib.Tactic

open Finset Polynomial
open scoped Nat
set_option maxHeartbeats 1600000
namespace Four.PrimePfaff
namespace TauCeti
variable {R : Type*}
theorem ascPochhammer_add_eval [Semiring R] (x : R) (k m : ℕ) :
    (ascPochhammer R (k + m)).eval x =
      (ascPochhammer R k).eval x * (ascPochhammer R m).eval (x + k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, ascPochhammer_succ_eval, ih, ascPochhammer_succ_eval, mul_assoc,
      Nat.cast_add, add_assoc]

theorem ascPochhammer_eval_ne_zero_of_le [Semiring R] {x : R} {k n : ℕ} (hkn : k ≤ n)
    (h : (ascPochhammer R n).eval x ≠ 0) : (ascPochhammer R k).eval x ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
  rw [ascPochhammer_add_eval] at h
  exact left_ne_zero_of_mul h


theorem ascPochhammer_eval_neg_natCast [Ring R] (n k : ℕ) :
    (ascPochhammer R k).eval (-(n : R)) = (-1) ^ k * k.factorial * n.choose k := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc]

theorem ascPochhammer_eval_neg_sub_add_one [Ring R] (b : R) (k : ℕ) :
    (ascPochhammer R k).eval (-b - k + 1) = (-1) ^ k * (ascPochhammer R k).eval b := by
  -- `-b - k + 1` is `-r` for `r = b + k - 1`, and the falling factorial of `r` of length `k`
  -- is the rising factorial from `r - k + 1 = b`.
  have hneg : -b - k + 1 = -(b + k - 1) := by abel
  have hshift : b + k - 1 - k + 1 = b := by abel
  rw [hneg, ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_ascPochhammer,
    hshift]

theorem sum_neg_one_pow_mul_choose_ascPochhammer [CommRing R] (n : ℕ) (b c : R) :
    ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * n.choose k * (ascPochhammer R k).eval b *
      (ascPochhammer R (n - k)).eval (c + k) = (ascPochhammer R n).eval (c - b) := by
  have hD (r : R) (m : ℕ) :
      (descPochhammer ℤ m).smeval r = (ascPochhammer R m).eval (r - m + 1) := by
    rw [descPochhammer_smeval_eq_ascPochhammer, ascPochhammer_smeval_eq_eval]
  have h := Ring.descPochhammer_smeval_add (r := -b) (s := c + n - 1) n (Commute.all _ _)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [hD] at h
  have hcb : -b + (c + n - 1) - n + 1 = c - b := by ring
  rw [hcb] at h
  rw [h]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hck : c + (n : R) - 1 - ((n : R) - k) + 1 = c + k := by ring
  rw [ascPochhammer_eval_neg_sub_add_one, Nat.cast_sub hk', hck]
  ring
end TauCeti
private lemma ascPochhammer_eval_add_eq_sum {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    (ascPochhammer R n).eval (a+b) = ∑ i ∈ range (n+1), (n.choose i : R) *
      (ascPochhammer R i).eval a * (ascPochhammer R (n-i)).eval b := by
  have hD (x : R) (k : ℕ) : (descPochhammer ℤ k).smeval (-x) =
      (-1:R)^k * (ascPochhammer R k).eval x := by
    rw [descPochhammer_smeval_eq_ascPochhammer, ascPochhammer_smeval_eq_eval,
      TauCeti.ascPochhammer_eval_neg_sub_add_one]
  have h := Ring.descPochhammer_smeval_add (r := -a) (s := -b) n (Commute.all _ _)
  rw [← neg_add, hD, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  apply_fun (fun x : R => (-1:R)^n * x) at h
  simp only [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at h
  rw [h, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [hD,hD]
  have hs : (-1:R)^n * ((-1:R)^k * (-1:R)^(n-k)) = 1 := by
    rw [← pow_add, Nat.add_sub_of_le hk', ← mul_pow]; simp
  linear_combination ((n.choose k:R)*(ascPochhammer R k).eval a*(ascPochhammer R (n-k)).eval b)*hs

theorem ascPochhammer_eval_neg_natCast_div_factorial {K : Type*} [Field K] [CharZero K]
    (m k : ℕ) :
    (ascPochhammer K k).eval (-(m : K)) / (k ! : K) = (-1 : K) ^ k * (m.choose k : K) := by
  rw [TauCeti.ascPochhammer_eval_neg_natCast]
  have hk : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp [hk]

private lemma ascPochhammer_eval_split {R : Type*} [CommSemiring R] {k n : ℕ} (hkn : k ≤ n)
    (a : R) :
    (ascPochhammer R n).eval a =
      (ascPochhammer R k).eval a * (ascPochhammer R (n - k)).eval (a + k) := by
  conv_lhs => rw [← Nat.add_sub_of_le hkn, TauCeti.ascPochhammer_add_eval]

private lemma ascPochhammer_eval_one_sub_sub_nat_mul {R : Type*} [CommRing R]
    {k n : ℕ} (hkn : k ≤ n) (u : R) :
    (ascPochhammer R k).eval (1 - u - n) * (ascPochhammer R (n - k)).eval u =
      (-1 : R) ^ k * (ascPochhammer R n).eval u := by
  have h1 := TauCeti.ascPochhammer_eval_neg_sub_add_one (u + ((n - k : ℕ) : R)) k
  rw [show -(u + ((n - k : ℕ) : R)) - (k : R) + 1 = 1 - u - n by
    rw [Nat.cast_sub hkn]; ring] at h1
  rw [h1, mul_comm _ ((ascPochhammer R (n - k)).eval u), ← mul_assoc, mul_comm _ ((-1 : R) ^ k),
    mul_assoc, ← TauCeti.ascPochhammer_add_eval u (n - k) k, Nat.sub_add_cancel hkn]

private lemma ascPochhammer_eval_eq_neg_one_pow_mul {R : Type*} [CommRing R]
    {k n : ℕ} (hkn : k ≤ n) (u : R) :
    (ascPochhammer R n).eval u =
      (-1 : R) ^ k * ((ascPochhammer R k).eval (1 - u - n) * (ascPochhammer R (n - k)).eval u) := by
  rw [ascPochhammer_eval_one_sub_sub_nat_mul hkn u, ← mul_assoc, ← mul_pow]; simp

private lemma ascPochhammer_eval_one_sub_sub_nat_ne_zero {K : Type*} [Field K]
    {k n : ℕ} {u : K} (hkn : k ≤ n) (hu : (ascPochhammer K n).eval u ≠ 0) :
    (ascPochhammer K k).eval (1 - u - n) ≠ 0 :=
  left_ne_zero_of_mul
    ((ascPochhammer_eval_one_sub_sub_nat_mul hkn u).symm ▸
      mul_ne_zero (pow_ne_zero k (by norm_num)) hu)

private lemma neg_one_pow_sq {R : Type*} [CommRing R] (k : ℕ) : ((-1 : R) ^ k) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num
private lemma sum_choose_pfaffSaalschutz_poly {R : Type*} [CommRing R] (a b c : R) (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : R) *
      (ascPochhammer R (n - k)).eval (a + b - c) * (ascPochhammer R (n - k)).eval (c + k) *
      (ascPochhammer R k).eval (c - a) * (ascPochhammer R k).eval (c - b) =
      (ascPochhammer R n).eval a * (ascPochhammer R n).eval b := by
  calc _ = ∑ k ∈ range (n + 1), ∑ i ∈ range (k + 1),
        (n.choose i : R) * ((n - i).choose (k - i) : R) *
        (ascPochhammer R (n - i)).eval (a + b - c) * (ascPochhammer R i).eval (1 - a - n) *
        (-1 : R) ^ k * (ascPochhammer R k).eval (c - a) *
        (ascPochhammer R (n - k)).eval (c + k) := by
        refine sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
        have hcb : (ascPochhammer R k).eval (c - b) =
            (-1 : R) ^ k * ∑ i ∈ range (k + 1), (k.choose i : R) *
              (ascPochhammer R i).eval (1 - a - n) *
              (ascPochhammer R (k - i)).eval (a + b - c + ((n - k : ℕ) : R)) := by
          have hmul : (-1 : R) ^ k * (ascPochhammer R k).eval (-(c - b) - k + 1) =
              (ascPochhammer R k).eval (c - b) := by
            rw [TauCeti.ascPochhammer_eval_neg_sub_add_one, ← mul_assoc, ← mul_pow]; simp
          rw [← hmul,
            show -(c - b) - (k : R) + 1 = (1 - a - n) + (a + b - c + ((n - k : ℕ) : R)) by
              rw [Nat.cast_sub hkn]; ring, ascPochhammer_eval_add_eq_sum]
        rw [hcb, ← mul_assoc, mul_sum]
        refine sum_congr rfl fun i hi ↦ ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
        have hcomb : (n.choose k : R) * (k.choose i : R) =
            (n.choose i : R) * ((n - i).choose (k - i) : R) := by
          simpa only [Nat.cast_mul] using
            congrArg (Nat.cast : ℕ → R) (Nat.choose_mul (n := n) (k := k) (s := i) hkn hik)
        have hpoch : (ascPochhammer R (n - k)).eval (a + b - c) *
            (ascPochhammer R (k - i)).eval (a + b - c + ((n - k : ℕ) : R)) =
            (ascPochhammer R (n - i)).eval (a + b - c) := by
          rw [← TauCeti.ascPochhammer_add_eval, show (n - k) + (k - i) = n - i by omega]
        calc _ = ((n.choose k : R) * (k.choose i : R)) *
                ((ascPochhammer R (n - k)).eval (a + b - c) *
                  (ascPochhammer R (k - i)).eval (a + b - c + ((n - k : ℕ) : R))) *
                ((ascPochhammer R i).eval (1 - a - n) * (-1 : R) ^ k *
                  (ascPochhammer R k).eval (c - a) * (ascPochhammer R (n - k)).eval (c + k)) := by
              ring
          _ = _ := by rw [hcomb, hpoch]; ring
    _ = ∑ i ∈ range (n + 1), ∑ k ∈ Ico i (n + 1),
        (n.choose i : R) * ((n - i).choose (k - i) : R) *
        (ascPochhammer R (n - i)).eval (a + b - c) * (ascPochhammer R i).eval (1 - a - n) *
        (-1 : R) ^ k * (ascPochhammer R k).eval (c - a) *
        (ascPochhammer R (n - k)).eval (c + k) := by
        simp_rw [range_eq_Ico]; rw [← sum_Ico_Ico_comm]
    _ = ∑ i ∈ range (n + 1), (ascPochhammer R n).eval a *
        ((n.choose i : R) * (ascPochhammer R i).eval (c - a) *
          (ascPochhammer R (n - i)).eval (a + b - c)) := by
        refine sum_congr rfl fun i hi ↦ ?_
        have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [sum_Ico_eq_sum_range, show n + 1 - i = (n - i) + 1 by omega]
        have ha : ((-1 : R) ^ i * (ascPochhammer R i).eval (1 - a - n)) *
            (ascPochhammer R (n - i)).eval a = (ascPochhammer R n).eval a := by
          rw [mul_assoc, ascPochhammer_eval_one_sub_sub_nat_mul hin a, ← mul_assoc, ← mul_pow]
          simp
        calc _ = (n.choose i : R) * (ascPochhammer R (n - i)).eval (a + b - c) *
                ((-1 : R) ^ i * (ascPochhammer R i).eval (1 - a - n)) *
                (ascPochhammer R i).eval (c - a) *
                ∑ m ∈ range (n - i + 1), (-1 : R) ^ m * ((n - i).choose m : R) *
                  (ascPochhammer R m).eval ((c + i) - a) *
                  (ascPochhammer R (n - i - m)).eval ((c + i) + m) := by
              rw [mul_sum]; refine sum_congr rfl fun m _ ↦ ?_
              rw [Nat.add_sub_cancel_left, show n - (i + m) = n - i - m by omega, pow_add,
                TauCeti.ascPochhammer_add_eval (c - a) i m,
                show c - a + (i : R) = (c + i) - a by ring,
                Nat.cast_add, show c + ((i : R) + m) = (c + i) + m by ring]; ring
          _ = (n.choose i : R) * (ascPochhammer R i).eval (c - a) *
                (ascPochhammer R (n - i)).eval (a + b - c) *
                (((-1 : R) ^ i * (ascPochhammer R i).eval (1 - a - n)) *
                  (ascPochhammer R (n - i)).eval a) := by
              rw [TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer (n - i) ((c + i) - a) (c + i),
                show (c + i) - ((c + i) - a) = a by ring]; ring
          _ = _ := by rw [ha]; ring
    _ = (ascPochhammer R n).eval a * (ascPochhammer R n).eval b := by
        rw [← mul_sum, ← ascPochhammer_eval_add_eq_sum (c - a) (a + b - c) n,
          show (c - a) + (a + b - c) = b by ring]
private theorem pfaff_eval {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (A B E : K) (hE : (ascPochhammer K n).eval E ≠ 0)
    (hEAB : (ascPochhammer K n).eval (E-A-B) ≠ 0) :
    (∑ k ∈ range (n+1), (ascPochhammer K k).eval (-(n:K)) * (ascPochhammer K k).eval A *
     (ascPochhammer K k).eval B / ((k.factorial:K) * (ascPochhammer K k).eval E *
      (ascPochhammer K k).eval (1+A+B-E-n))) =
      ((ascPochhammer K n).eval (E-A) * (ascPochhammer K n).eval (E-B)) /
       ((ascPochhammer K n).eval E * (ascPochhammer K n).eval (E-A-B)) := by
  rw [eq_div_iff (mul_ne_zero hE hEAB), sum_mul,
    ← sum_choose_pfaffSaalschutz_poly (E - A) (E - B) E n]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hkf : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hEk : (ascPochhammer K k).eval E ≠ 0 := TauCeti.ascPochhammer_eval_ne_zero_of_le hkn hE
  have hFk : (ascPochhammer K k).eval (1 + A + B - E - n) ≠ 0 := by
    simpa only [show 1 - (E - A - B) - (n : K) = 1 + A + B - E - n by ring] using
      ascPochhammer_eval_one_sub_sub_nat_ne_zero hkn hEAB
  have hneg : (ascPochhammer K k).eval (-(n : K)) =
      (-1 : K) ^ k * (n.choose k : K) * (k ! : K) :=
    (div_eq_iff hkf).mp (ascPochhammer_eval_neg_natCast_div_factorial n k)
  have hFsolve := ascPochhammer_eval_eq_neg_one_pow_mul hkn (E - A - B)
  rw [show 1 - (E - A - B) - (n : K) = 1 + A + B - E - n by ring] at hFsolve
  simp only [show (E - A) + (E - B) - E = E - A - B by ring, sub_sub_cancel]
  rw [hneg, ascPochhammer_eval_split hkn E, hFsolve]
  field_simp [hkf, hEk, hFk]; rw [neg_one_pow_sq]; ring
open Four.Tower
private lemma eval_rising (x : ℚ) (k : ℕ) : (ascPochhammer ℚ k).eval x = Centre.rising x k := by
  induction k with
  | zero => simp [Centre.rising]
  | succ k ih => rw [ascPochhammer_succ_eval, Centre.rising_succ, ih]

theorem pfaff (n : ℕ) (a b c : ℚ) (hc : Centre.rising c n ≠ 0) (hd : Centre.rising (c-a-b) n ≠ 0) :
    (∑ k ∈ Finset.range (n+1), Centre.rising (-(n:ℚ)) k * Centre.rising a k * Centre.rising b k /
      (Centre.fac k * Centre.rising c k * Centre.rising (1+a+b-c-n) k)) =
    Centre.rising (c-a) n * Centre.rising (c-b) n / (Centre.rising c n * Centre.rising (c-a-b) n) := by
  simpa only [eval_rising, Centre.fac] using pfaff_eval n a b c (by simpa only [eval_rising] using hc)
    (by simpa only [eval_rising] using hd)
end Four.PrimePfaff

