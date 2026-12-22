import Four.SZData
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The two components of the Singer–Zhao expression

Keep the columns arbitrary here. The integer tables are exactly the
coefficients of the two coordinates, as verified by normalization on each
of the four possible residues of the smallest index.
-/
namespace Four.SZ
open Four.Arithmetic Finset
variable {K : Type*} [CommRing K] (f : ℕ → K) (i : K)

def partU (r : ℕ) := ∑ s ∈ range 4, f (17 + 4*r + s)
def partT (r u v w : ℕ) :=
  ∑ s ∈ range 4, ∑ t ∈ range 4, i^(u*t+v*s+w*r) * f (33+16*r+4*s+t)

def sectionSum (r : ℕ) :=
  (15 - 66*i) * partU f r -
    48 * ((1+i)*partT f i r 1 1 0 - (1+2*i)*partT f i r 1 1 1 +
      2*(1-i)*partT f i r 1 0 1 - 3*(1-i)*partT f i r 1 0 0)

set_option maxRecDepth 4096
set_option maxHeartbeats 3500000

private lemma powers (hi : i^2 = -1) :
    i^3 = -i ∧ i^4 = 1 ∧ i^5 = i ∧ i^6 = -1 ∧ i^7 = -i ∧ i^8 = 1 ∧ i^9 = i := by
  have h3 : i^3 = -i := by rw [pow_succ, hi, neg_one_mul]
  have h4 : i^4 = 1 := by rw [pow_succ, h3, neg_mul, ← sq, hi, neg_neg]
  have h5 : i^5 = i := by rw [pow_succ, h4, one_mul]
  have h6 : i^6 = -1 := by rw [pow_succ, h5, ← sq, hi]
  have h7 : i^7 = -i := by rw [pow_succ, h6, neg_one_mul]
  have h8 : i^8 = 1 := by rw [pow_succ, h7, neg_mul, ← sq, hi, neg_neg]
  exact ⟨h3,h4,h5,h6,h7,h8,by rw [pow_succ, h8, one_mul]⟩

private lemma part0 (hi : i^2 = -1) :
    ev f blockReal0 1 + i * ev f blockImag0 1 = sectionSum f i 0 := by
  obtain ⟨h3,h4,h5,h6,h7,h8,h9⟩ := powers i hi
  simp only [sectionSum, partU, partT, sum_range_succ, sum_range_zero, blockReal0, blockImag0,
    ev, Int.cast_zero, zero_mul, zero_add, add_zero, Nat.reduceAdd, Nat.reduceMul,
    hi, h3, h4, h5, h6, pow_one, pow_zero]
  ring_nf
  simp only [hi]
  ring

private lemma part1 (hi : i^2 = -1) :
    ev f blockReal1 1 + i * ev f blockImag1 1 = sectionSum f i 1 := by
  obtain ⟨h3,h4,h5,h6,h7,h8,h9⟩ := powers i hi
  simp only [sectionSum, partU, partT, sum_range_succ, sum_range_zero, blockReal1, blockImag1,
    ev, Int.cast_zero, zero_mul, zero_add, add_zero, Nat.reduceAdd, Nat.reduceMul,
    hi, h3, h4, h5, h6, h7, pow_one, pow_zero]
  ring_nf
  simp only [hi]
  ring

private lemma part2 (hi : i^2 = -1) :
    ev f blockReal2 1 + i * ev f blockImag2 1 = sectionSum f i 2 := by
  obtain ⟨h3,h4,h5,h6,h7,h8,h9⟩ := powers i hi
  simp only [sectionSum, partU, partT, sum_range_succ, sum_range_zero, blockReal2, blockImag2,
    ev, Int.cast_zero, zero_mul, zero_add, add_zero, Nat.reduceAdd, Nat.reduceMul,
    hi, h3, h4, h5, h6, h7, h8, pow_one, pow_zero]
  ring_nf
  simp only [hi]
  ring

private lemma part3 (hi : i^2 = -1) :
    ev f blockReal3 1 + i * ev f blockImag3 1 = sectionSum f i 3 := by
  obtain ⟨h3,h4,h5,h6,h7,h8,h9⟩ := powers i hi
  simp only [sectionSum, partU, partT, sum_range_succ, sum_range_zero, blockReal3, blockImag3,
    ev, Int.cast_zero, zero_mul, zero_add, add_zero, Nat.reduceAdd, Nat.reduceMul,
    hi, h3, h4, h5, h6, h7, h8, h9, pow_one, pow_zero]
  ring_nf
  simp only [hi]
  ring

theorem components (hi : i^2 = -1) :
    ev f targetReal 1 + i * ev f targetImag 1 =
      (∑ r ∈ range 4, sectionSum f i r) - 192*(1-i)*(3*f 2+f 1+9*f 113-33*f 114) := by
  have hfix : ev f fixReal 1 + i * ev f fixImag 1 =
      -192*(1-i)*(3*f 2+f 1+9*f 113-33*f 114) := by
    norm_num [fixReal, fixImag, ev]
    ring
  rw [targetReal, targetImag]
  simp only [add_eval, sum_range_succ, sum_range_zero, zero_add]
  rw [← part0 f i hi, ← part1 f i hi, ← part2 f i hi, ← part3 f i hi]
  linear_combination hfix

theorem section_add :
    (∑ r ∈ range 4, sectionSum f i r) =
      (15 - 66*i) * (∑ r ∈ range 4, partU f r) -
        48 * ((1+i)*(∑ r ∈ range 4, partT f i r 1 1 0) -
        (1+2*i)*(∑ r ∈ range 4, partT f i r 1 1 1) +
        2*(1-i)*(∑ r ∈ range 4, partT f i r 1 0 1) -
        3*(1-i)*(∑ r ∈ range 4, partT f i r 1 0 0)) := by
  simp only [sectionSum, sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum]

end Four.SZ
