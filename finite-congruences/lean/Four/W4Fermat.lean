import Four.W4Base
import Four.W4Depth
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Dvd

/-! # Normalizing the parameter of weight one

The doubling identities use H₁(1). To apply the original certificates
we identify it with one quarter of the Fermat quotient, in both
congruence classes of p modulo 4. -/

namespace Four.WeightFour
open Finset Depth

private lemma sumCastQuot (p : ℕ) [Fact p.Prime] (hp : 5 < p) :
    (∑ k ∈ Ico 1 p, p.choose k / p) = 2*((2^(p-1)-1)/p) := by
  have hpr := Fact.out (p := p.Prime)
  have h : p * (∑ k ∈ Ico 1 p, p.choose k / p) = 2*(2^(p-1)-1) := by
    rw [mul_sum]
    calc
      _ = ∑ k ∈ Ico 1 p, p.choose k := by
        apply sum_congr rfl
        intro k hk
        rw [mem_Ico] at hk
        exact Nat.mul_div_cancel' (hpr.dvd_choose_self (by omega) hk.2)
      _ = 2*(2^(p-1)-1) := by
        have hs := Nat.sum_range_choose p
        rw [sum_range_succ, ← sum_range_add_sum_Ico _ (show 1 ≤ p by omega), sum_range_one,
          Nat.choose_zero_right, Nat.choose_self] at hs
        have hpw : 2^p = 2*2^(p-1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        omega
  have hd : p ∣ (2^(p-1)-1) := by
    have hd' : p ∣ 2*(2^(p-1)-1) := ⟨_,h.symm⟩
    exact (hpr.dvd_mul.mp hd').resolve_left
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  apply Nat.mul_left_cancel hpr.pos
  rw [h, mul_left_comm p 2, Nat.mul_div_cancel' hd]

variable {p : ℕ} [Fact p.Prime]

private lemma choosePred (k : ℕ) (hk : k < p) :
    ((p-1).choose k : ZMod p) = (-1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpr : p.Prime := Fact.out
    have hd := hpr.dvd_choose_self (Nat.succ_ne_zero _) hk
    have h0 : (p.choose (k+1) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hd
    have hc := Nat.choose_succ_succ (p-1) k
    simp only [Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ p by omega)] at hc
    rw [hc, Nat.cast_add, ih (by omega)] at h0
    rw [pow_succ]
    linear_combination h0

private lemma chooseQuot (k : ℕ) (hk : k ∈ Ico 1 p) :
    ((p.choose k / p : ℕ) : ZMod p) = (-1)^(k-1) * (k:ZMod p)⁻¹ := by
  rw [mem_Ico] at hk
  have hpr : p.Prime := Fact.out
  have hd := hpr.dvd_choose_self (by omega : k ≠ 0) hk.2
  have hm : p.choose k / p * k = (p-1).choose (k-1) := by
    have h := Nat.succ_mul_choose_eq (p-1) (k-1)
    simp only [Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ p by omega), Nat.sub_add_cancel hk.1] at h
    apply Nat.mul_left_cancel hpr.pos
    rw [← mul_assoc, Nat.mul_div_cancel' hd, h]
  rw [← div_eq_mul_inv]
  apply (eq_div_iff (mt (ZMod.natCast_eq_zero_iff k p).mp (Nat.not_dvd_of_pos_of_lt hk.1 hk.2))).mpr
  rw [← Nat.cast_mul, hm, choosePred _ (by omega : k-1 < p)]

private lemma signedSum (hp : 5 < p) :
    (∑ k ∈ Ico 1 p, ((p.choose k / p : ℕ) : ZMod p)) =
      (H1 p 1 1 + H1 p 1 3) - (H1 p 1 0 + H1 p 1 2) := by
  obtain ⟨h₁,d₁⟩ := decomp hp (a := 1) (by decide)
  obtain ⟨h₀,d₀⟩ := decomp hp (a := 0) (by decide)
  rw [of_strand, of_strand, of_strand, of_strand, ← sum_union d₁, ← sum_union d₀,
    ← h₁, ← h₀, parity, parity, sum_filter, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  simp only [chooseQuot k hk, neg_one_pow_eq_ite, Nat.even_iff, pow_one]
  rw [mem_Ico] at hk
  split_ifs <;> first | omega | simp

/-- Both label conventions give H₁(1) = q_p(2)/4. -/
theorem A_eq_single (hp : 5 < p) : A p = H1 p 1 1 := by
  have hs := congrArg (fun n : ℕ => (n:ZMod p)) (sumCastQuot p hp)
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_two, signedSum hp,
    single_1_0 hp, single_1_2 hp, single_1_3 hp] at hs
  have hu : (2 : ZMod p) ≠ 0 := nz hp (n := 2) (by decide) (by decide)
  have hv : (4 : ZMod p) ≠ 0 := nz hp (n := 4) (by decide) (by decide)
  rw [A, div_eq_iff hv]
  apply mul_left_cancel₀ hu
  linear_combination -hs

/-- The proof vector of the colored sums is exactly the original 373-column vector. -/
theorem evalVec_eq_Wvec (hp : 5 < p) : evalVec p = Wvec p := by
  funext i
  simp only [evalVec, Wvec, A_eq_single hp]

end Four.WeightFour
