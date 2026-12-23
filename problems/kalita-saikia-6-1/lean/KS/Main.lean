import KS.Powers
import KS.Lift
import Mathlib.Data.Int.ModEq

/-! # Kalita–Saikia, Conjecture 6.1 (arXiv:2612.30858v1, p. 12)

The defining product is cut off at n for coefficient n. The lemma
`term_spec` characterizes its factors by clearing the unit denominator.
The two residue formulas hold for all k, including k=0.
-/
namespace KS
open Finset
noncomputable section

def M (k n : ℕ) : ℤ := cf n ((∏ i ∈ range n, term (i+1))^k)
theorem M_eq (k n : ℕ) : M k n = cf n (F^k) := (M_product k n).symm

theorem mixed {n : ℕ} (h : n%8=3 ∨ n%8=5) :
    4 ∣ (2*diff n (C*S) - tau n) := mix_diff rep2 rep4 h

theorem residue_three (k n : ℕ) (h : n%8=3) :
    M k (4*n) - M k n ≡ 8*tau n*(k.choose 3 : ℤ) [ZMOD 32] := by
  have a := split32 k (Or.inl h)
  rw [sq2_three h] at a
  have b := sq3_parity n
  have c := rep2 h
  have u : 4 ∣ (2*cf n (S^3) + tau n) := by omega
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := u
  rw [M_eq,M_eq,Int.modEq_iff_dvd]
  change 32 ∣ 8*tau n*(k.choose 3 : ℤ) - diff n (F^k)
  refine ⟨y*k.choose 3-x,?_⟩
  linear_combination 8*(k.choose 3:ℤ)*hy - hx

theorem residue_five (k n : ℕ) (h : n%8=5) :
    M k (4*n) - M k n ≡ 8*tau n*(k.choose 2 : ℤ) [ZMOD 32] := by
  have a := split32 k (Or.inr h)
  rw [sq2_five h] at a
  have b := sq3_parity n
  rw [R2_five h,sub_zero] at b
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  obtain ⟨z,hz⟩ := rep4 h
  rw [M_eq,M_eq,Int.modEq_iff_dvd]
  change 32 ∣ 8*tau n*(k.choose 2 : ℤ) - diff n (F^k)
  refine ⟨y*k.choose 3-z*k.choose 2-x,?_⟩
  linear_combination 16*(k.choose 3:ℤ)*hy - 8*(k.choose 2:ℤ)*hz - hx

private lemma cancel32 {u v z : ℤ} {b : ℕ} (hz : 2 ∣ z) (hb : 2 ∣ b)
    (e : u-v ≡ 8*z*(b:ℤ) [ZMOD 32]) : u ≡ v [ZMOD 32] := by
  rw [Int.modEq_iff_dvd] at e ⊢
  obtain ⟨s,hs⟩ := hz
  obtain ⟨t,ht⟩ := hb
  obtain ⟨w,hw⟩ := e
  rw [hs,ht,Nat.cast_mul,Nat.cast_ofNat] at hw
  refine ⟨w-s*t,?_⟩
  linear_combination hw

/-- The first part of Conjecture 6.1. -/
theorem conjecture_A {k n : ℕ} (_hk : 1≤k) (_hn : 1≤n)
    (hk : k%4=1) (hn : n%8=3 ∨ n%8=5) : M k (4*n) ≡ M k n [ZMOD 32] := by
  have t := tau_even hn
  obtain ⟨a,b⟩ := choose_even hk
  rcases hn with h|h
  · exact cancel32 t b (residue_three k n h)
  · exact cancel32 t a (residue_five k n h)

/-- The second assertion holds for every multiple of four. -/
theorem multiple_four {k n : ℕ} (hk : 4 ∣ k) (hn : n%8=5) :
    M k (4*n) ≡ M k n [ZMOD 128] := by
  rw [M_eq,M_eq,Int.modEq_iff_dvd,← neg_sub,dvd_neg]
  exact lift128 hn hk (base128 hn)

/-- The second part of Conjecture 6.1. -/
theorem conjecture_B {k n : ℕ} (_hk : 1≤k) (_hn : 1≤n)
    (hk : k%8=4) (hn : n%8=5) : M k (4*n) ≡ M k n [ZMOD 128] :=
  multiple_four (by omega) hn

/-- Both assertions, with their original ranges and moduli. -/
theorem conjecture_6_1 (k n : ℕ) (hk : 1≤k) (hn : 1≤n) :
    (k%4=1 → (n%8=3 ∨ n%8=5) → M k (4*n) ≡ M k n [ZMOD 32]) ∧
    (k%8=4 → n%8=5 → M k (4*n) ≡ M k n [ZMOD 128]) :=
  ⟨conjecture_A hk hn, conjecture_B hk hn⟩
end
end KS
