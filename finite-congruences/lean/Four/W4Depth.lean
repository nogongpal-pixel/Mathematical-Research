import Four.WeightFour
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

/-! # Normalized depth-one sums and distributions -/
namespace Four.WeightFour
open Finset

namespace Depth
variable {p : ℕ} [Fact p.Prime]

lemma mod_four (hp : 5 < p) : p % 4 = 1 ∨ p % 4 = 3 := by
  have h := (Fact.out : p.Prime).eq_two_or_odd
  omega

def strand (p a : ℕ) := (Ico 1 p).filter fun j => rho p j = (a : ZMod 4)

lemma memStrand (hp : 5 < p) {a j : ℕ} :
    j ∈ strand p a ↔ 1 ≤ j ∧ j < p ∧
    (if p % 4 = 1 then (j+a)%4 = 0 else j%4 = a%4) := by
  simp only [strand, mem_filter, mem_Ico, and_assoc, rho]
  rcases mod_four hp with h|h
  · have h' : (p:ZMod 4) = 1 :=
      ZMod.val_injective 4 (by rw [ZMod.val_natCast, h]; rfl)
    rw [if_pos h, h', neg_one_mul, ← ZMod.val_natCast, ZMod.val_eq_zero, Nat.cast_add]
    rw [add_eq_zero_iff_neg_eq]
  · have h' : -(p:ZMod 4) = 1 := by
      rw [neg_eq_iff_eq_neg]
      exact ZMod.val_injective 4 (by rw [ZMod.val_natCast, h]; rfl)
    rw [if_neg (by omega), h', one_mul, ZMod.natCast_eq_natCast_iff]
    rfl

def parity (p a : ℕ) := (Ico 1 p).filter fun j => j % 2 = a

def half (p a c : ℕ) :=
  (parity p a).filter fun j => c*p ≤ 2*j ∧ 2*j < p + c*p

lemma memParity {p a j : ℕ} :
    j ∈ parity p a ↔ 1 ≤ j ∧ j < p ∧ j % 2 = a := by
  simp only [parity, mem_filter, mem_Ico, and_assoc]

lemma memHalf {p a c j : ℕ} :
    j ∈ half p a c ↔ 1 ≤ j ∧ j < p ∧ j%2 = a ∧ c*p ≤ 2*j ∧ 2*j < p+c*p := by
  simp only [half, mem_filter, memParity, and_assoc]

lemma decomp (hp : 5 < p) {a : ℕ} (ha : a < 2) :
    parity p a = strand p a ∪ strand p (a+2) ∧
    Disjoint (strand p a) (strand p (a+2)) := by
  constructor
  · ext j
    simp only [mem_union, memParity, memStrand hp]
    split <;> omega
  · apply disjoint_left.mpr
    intro j hj hj'
    simp only [memStrand hp] at hj hj'
    by_cases h : p%4 = 1 <;> simp only [h, if_true, if_false] at hj hj' <;> omega

lemma dbl_mem (hp : 5 < p) {a c j : ℕ} (hc : c < 2) (hj : j ∈ half p a c) :
    2*j-c*p ∈ strand p (2*a+c) := by
  rw [memHalf] at hj
  rw [memStrand hp]
  rcases show c = 0 ∨ c = 1 by omega with rfl|rfl <;>
    simp only [Nat.zero_mul, Nat.one_mul] at * <;> rcases mod_four hp with h|h <;>
    split <;> omega

lemma undbl_mem (hp : 5 < p) {a c j : ℕ} (ha : a < 2) (hc : c < 2)
    (hj : j ∈ strand p (2*a+c)) :
    (j+c*p)/2 ∈ half p a c ∧ 2*((j+c*p)/2)-c*p = j := by
  rw [memStrand hp] at hj
  rw [memHalf]
  rcases show c = 0 ∨ c = 1 by omega with rfl|rfl <;>
    simp only [Nat.zero_mul, Nat.one_mul] at * <;> rcases mod_four hp with h|h <;>
    split at hj <;> omega

lemma of_strand (p s a : ℕ) [Fact p.Prime] :
    H1 p s a = ∑ j ∈ strand p a, (j : ZMod p)⁻¹ ^ s := by
  simp only [H1, strand, one_div, inv_pow]

lemma nz (hp : 5 < p) {n : ℕ} (h : 1 ≤ n) (h' : n ≤ 5) :
    (n : ZMod p) ≠ 0 :=
  mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt h (h'.trans_lt hp))

lemma dbl_term (hp : 5 < p) {a c j : ℕ} (hj : j ∈ half p a c) (s : ℕ) :
    (j : ZMod p)⁻¹ ^ s = 2^s * (((2*j-c*p : ℕ) : ZMod p)⁻¹ ^ s) := by
  have ht : (2:ZMod p) ≠ 0 := nz hp (n := 2) (by decide) (by decide)
  rw [Nat.cast_sub (memHalf.mp hj).2.2.2.1, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self,
    mul_zero, sub_zero, Nat.cast_two, ← mul_pow, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ ht, one_mul]

lemma dsum (hp : 5 < p) (r a c : ℕ) (ha : a < 2) (hc : c < 2) :
    (∑ j ∈ half p a c, (j : ZMod p)⁻¹ ^ r) = 2^r * H1 p r (2*a+c) := by
  rw [of_strand, mul_sum]
  apply sum_nbij' (fun j => 2*j-c*p) (fun j => (j+c*p)/2)
  · exact fun _ h => dbl_mem hp hc h
  · exact fun _ h => (undbl_mem hp ha hc h).1
  · intro j h
    rw [memHalf] at h
    omega
  · exact fun _ h => (undbl_mem hp ha hc h).2
  · exact fun _ h => dbl_term hp h r

lemma halve (hp : 5 < p) (r : ℕ) :
    H1 p r 0 + H1 p r 2 = 2^r * (H1 p r 0 + H1 p r 1) := by
  have h : parity p 0 = half p 0 0 ∪ half p 0 1 := by
    ext j
    simp only [memParity, mem_union, memHalf, Nat.zero_mul, Nat.one_mul]
    omega
  have hd : Disjoint (half p 0 0) (half p 0 1) := by
    apply disjoint_left.mpr
    intro j h₀ h₁
    simp only [memHalf, Nat.zero_mul, Nat.one_mul] at h₀ h₁
    omega
  obtain ⟨h',hd'⟩ := decomp hp (a := 0) (by decide)
  rw [of_strand p r 2, of_strand p r 0, ← sum_union hd', ← h', h, sum_union hd,
    dsum hp r 0 0 (by decide) (by decide), dsum hp r 0 1 (by decide) (by decide), mul_add, ← of_strand p r 0]

lemma reflect (hp : 5 < p) (r a : ℕ) (ha : a < 4) :
    H1 p r (3-a) = (-1)^r * H1 p r a := by
  rw [of_strand, of_strand, mul_sum]
  apply sum_nbij' (fun j => p-j) (fun j => p-j)
  · intro j hj
    rw [memStrand hp] at *
    rcases mod_four hp with h|h <;> by_cases h' : p%4 = 1 <;>
      simp only [h', if_true, if_false] at hj ⊢ <;> omega
  · intro j hj
    rw [memStrand hp] at *
    rcases mod_four hp with h|h <;> by_cases h' : p%4 = 1 <;>
      simp only [h', if_true, if_false] at hj ⊢ <;> omega
  · intro j hj
    rw [memStrand hp] at hj
    omega
  · intro j hj
    rw [memStrand hp] at hj
    omega
  intro j hj
  rw [memStrand hp] at hj
  rw [Nat.cast_sub hj.2.1.le, ZMod.natCast_self, zero_sub, inv_neg,
    ← mul_pow, neg_one_mul, neg_neg]

end Depth
open Depth
variable {p : ℕ} [Fact p.Prime]

theorem single_1_0 (hp : 5 < p) : H1 p 1 0 = -3 * H1 p 1 1 := by
  have h := halve hp 1
  have e := reflect hp 1 1 (by decide)
  norm_num at h e
  linear_combination -h + e

theorem single_1_1 (_hp : 5 < p) : H1 p 1 1 = 1 * H1 p 1 1 :=
  (one_mul _).symm

theorem single_1_2 (hp : 5 < p) : H1 p 1 2 = -1 * H1 p 1 1 := by
  simpa only [pow_one] using reflect hp 1 1 (by decide)

theorem single_1_3 (hp : 5 < p) : H1 p 1 3 = 3 * H1 p 1 1 := by
  have h := reflect hp 1 0 (by decide)
  rw [single_1_0 hp] at h
  norm_num at h
  exact h

theorem single_2_0 (hp : 5 < p) : H1 p 2 0 = -1 * B p := by
  have h := halve hp 2
  have e := reflect hp 2 1 (by decide)
  norm_num at h e
  unfold B
  have hv : (3:ZMod p) ≠ 0 := nz hp (n:=3) (by decide) (by decide)
  apply mul_left_cancel₀ hv
  linear_combination -h + e

theorem single_2_1 (_hp : 5 < p) : H1 p 2 1 = 1 * B p :=
  (one_mul _).symm

theorem single_2_2 (hp : 5 < p) : H1 p 2 2 = 1 * B p := by
  simpa [B] using reflect hp 2 1 (by decide)

theorem single_2_3 (hp : 5 < p) : H1 p 2 3 = -1 * B p := by
  have h := reflect hp 2 0 (by decide)
  rw [single_2_0 hp] at h
  simpa using h

theorem single_4_0 (hp : 5 < p) : H1 p 4 0 = -1 * D p := by
  have h := halve hp 4
  have e := reflect hp 4 1 (by decide)
  norm_num at h e
  unfold D
  have hv₃ : (3:ZMod p) ≠ 0 := nz hp (n:=3) (by decide) (by decide)
  have hv₅ : (5:ZMod p) ≠ 0 := nz hp (n:=5) (by decide) (by decide)
  apply mul_left_cancel₀ (mul_ne_zero hv₃ hv₅)
  linear_combination -h + e

theorem single_4_1 (_hp : 5 < p) : H1 p 4 1 = 1 * D p :=
  (one_mul _).symm

theorem single_4_2 (hp : 5 < p) : H1 p 4 2 = 1 * D p := by
  have h := reflect hp 4 1 (by decide)
  norm_num at h
  simpa [D] using h

theorem single_4_3 (hp : 5 < p) : H1 p 4 3 = -1 * D p := by
  have h := reflect hp 4 0 (by decide)
  rw [single_4_0 hp] at h
  norm_num at h
  simpa using h

theorem single_3_0 (hp : 5 < p) : H1 p 3 0 = -9 * C p := by
  have h := halve hp 3
  have r := reflect hp 3 1 (by decide)
  have s := reflect hp 3 0 (by decide)
  norm_num at h r s
  have hv : (2:ZMod p) ≠ 0 := nz hp (n:=2) (by decide) (by decide)
  unfold C
  field_simp
  linear_combination h - r + 9 * s

theorem single_3_1 (hp : 5 < p) : H1 p 3 1 = 7 * C p := by
  have h := halve hp 3
  have r := reflect hp 3 1 (by decide)
  have s := reflect hp 3 0 (by decide)
  norm_num at h r s
  have hv : (2:ZMod p) ≠ 0 := nz hp (n:=2) (by decide) (by decide)
  unfold C
  field_simp
  linear_combination -h + r - 7 * s

theorem single_3_2 (hp : 5 < p) : H1 p 3 2 = -7 * C p := by
  have h := reflect hp 3 1 (by decide)
  rw [single_3_1 hp] at h
  norm_num at h
  simpa using h

theorem single_3_3 (hp : 5 < p) : H1 p 3 3 = 9 * C p := by
  have h := reflect hp 3 0 (by decide)
  rw [single_3_0 hp] at h
  norm_num at h
  exact h

end Four.WeightFour
