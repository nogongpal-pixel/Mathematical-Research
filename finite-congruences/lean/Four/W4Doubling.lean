import Four.W4Depth

/-! # Doubling on ordered pairs in both residue classes of the prime -/
namespace Four.WeightFour
open Finset

namespace Depth
variable {p : ℕ}

def ordPair (A B : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ B).filter fun jk => jk.1 < jk.2

def term (p : ℕ) [Fact p.Prime] (f g : ℕ) (jk : ℕ × ℕ) : ZMod p :=
  (jk.1 : ZMod p)⁻¹ ^ f * (jk.2 : ZMod p)⁻¹ ^ g

lemma ordered_H2 (p : ℕ) [Fact p.Prime] (f g a b : ℕ) :
    H2 p f g a b = ∑ t ∈ ordPair (strand p a) (strand p b), term p f g t := by
  rw [ordPair, sum_filter, sum_product]
  refine sum_congr rfl ?_
  intro j hj
  rw [← sum_filter]
  refine sum_congr ?_ ?_
  · ext k
    simp only [strand, mem_filter, mem_Ico]
    constructor
    · rintro ⟨⟨h₀,h₁⟩,h₂⟩
      exact ⟨⟨⟨by omega,h₁⟩,h₂⟩,h₀⟩
    · rintro ⟨⟨⟨_,h₁⟩,h₂⟩,h₀⟩
      exact ⟨⟨h₀,h₁⟩,h₂⟩
  · intro k _
    simp only [term, one_div, mul_inv, inv_pow]

lemma split_ord (A B C D : Finset ℕ) (hac : Disjoint A C) (hbd : Disjoint B D)
    (w : ℕ × ℕ → ZMod p) :
    (∑ t ∈ ordPair A B, w t) + (∑ t ∈ ordPair A D, w t) +
    (∑ t ∈ ordPair C B, w t) + (∑ t ∈ ordPair C D, w t) =
      ∑ t ∈ ordPair (A ∪ C) (B ∪ D), w t := by
  simp only [ordPair, sum_filter, sum_product, sum_union hac, sum_union hbd, sum_add_distrib]
  rw [add_assoc (_ + _)]

lemma split_half (a b : ℕ) (w : ℕ × ℕ → ZMod p) :
    (∑ t ∈ ordPair (parity p a) (parity p b), w t) =
      (∑ t ∈ ordPair (half p a 0) (half p b 0), w t) +
      (∑ t ∈ ordPair (half p a 1) (half p b 1), w t) +
      (∑ t ∈ (half p a 0 ×ˢ half p b 1), w t) := by
  have h : ordPair (parity p a) (parity p b) =
      ordPair (half p a 0) (half p b 0) ∪ ordPair (half p a 1) (half p b 1) ∪
      (half p a 0 ×ˢ half p b 1) := by
    ext ⟨j,k⟩
    simp only [ordPair, mem_filter, mem_product, mem_union, memParity, memHalf, zero_mul, one_mul]
    omega
  rw [h, sum_union, sum_union]
  all_goals
    apply disjoint_left.mpr
    rintro ⟨j,k⟩ hj hk
    simp only [ordPair, mem_filter, mem_product, mem_union, memHalf, zero_mul, one_mul] at hj hk
    omega

variable [Fact p.Prime]

lemma same_half (hp : 5 < p) (f g a b c : ℕ)
    (ha : a < 2) (hb : b < 2) (hc : c < 2) :
    (∑ t ∈ ordPair (half p a c) (half p b c), term p f g t) =
    2^(f+g) * H2 p f g (2*a+c) (2*b+c) := by
  rw [ordered_H2, mul_sum]
  apply sum_nbij' (fun t => (2*t.1-c*p,2*t.2-c*p)) (fun t => ((t.1+c*p)/2,(t.2+c*p)/2))
  · rintro ⟨j,k⟩ hjk
    simp only [ordPair, mem_filter, mem_product] at *
    rcases hjk with ⟨⟨hj,hk⟩,h⟩
    refine ⟨⟨dbl_mem hp hc hj, dbl_mem hp hc hk⟩, ?_⟩
    rw [memHalf] at hj hk
    omega
  · rintro ⟨j,k⟩ hjk
    simp only [ordPair, mem_filter, mem_product] at *
    rcases hjk with ⟨⟨hj,hk⟩,h⟩
    obtain ⟨hj',ej⟩ := undbl_mem hp ha hc hj
    obtain ⟨hk',ek⟩ := undbl_mem hp hb hc hk
    refine ⟨⟨hj',hk'⟩, ?_⟩
    omega
  · rintro ⟨j,k⟩ hjk
    simp only [ordPair, mem_filter, mem_product, memHalf, Prod.mk.injEq] at *
    omega
  · rintro ⟨j,k⟩ hjk
    simp only [ordPair, mem_filter, mem_product, Prod.mk.injEq] at *
    exact ⟨(undbl_mem hp ha hc hjk.1.1).2,(undbl_mem hp hb hc hjk.1.2).2⟩
  · rintro ⟨j,k⟩ hjk
    simp only [ordPair, mem_filter, mem_product] at hjk
    simp only [term, pow_add]
    rw [dbl_term hp hjk.1.1, dbl_term hp hjk.1.2, mul_mul_mul_comm]

lemma mixed_half (hp : 5 < p) (f g a b : ℕ) (ha : a < 2) (hb : b < 2) :
    (∑ t ∈ half p a 0 ×ˢ half p b 1, term p f g t) =
    2^(f+g) * (H1 p f (2*a) * H1 p g (2*b+1)) := by
  have h : (∑ t ∈ half p a 0 ×ˢ half p b 1, term p f g t) =
      (∑ j ∈ half p a 0, (j:ZMod p)⁻¹ ^ f) * (∑ k ∈ half p b 1, (k:ZMod p)⁻¹ ^ g) := by
    rw [sum_mul_sum, sum_product]
    rfl
  rw [h, dsum hp _ _ _ ha (by decide), dsum hp _ _ _ hb (by decide), pow_add, mul_mul_mul_comm, add_zero]

end Depth
open Depth

/-- Doubling the two indices preserves their order within each half of the interval.
The remaining rectangle factors into a product of single sums. -/
theorem doubling {p : ℕ} [Fact p.Prime] (hp : 5 < p) (f g a b : ℕ) (ha : a < 2) (hb : b < 2) :
    H2 p f g a b + H2 p f g a (b+2) + H2 p f g (a+2) b + H2 p f g (a+2) (b+2) =
      2^(f+g) * (H2 p f g (2*a) (2*b) + H2 p f g (2*a+1) (2*b+1) +
        H1 p f (2*a) * H1 p g (2*b+1)) := by
  obtain ⟨h₁,hd₁⟩ := decomp hp ha
  obtain ⟨h₂,hd₂⟩ := decomp hp hb
  rw [ordered_H2 p f g a b, ordered_H2 p f g a (b+2), ordered_H2 p f g (a+2) b,
    ordered_H2 p f g (a+2) (b+2), split_ord _ _ _ _ hd₁ hd₂, ← h₁, ← h₂, split_half,
    same_half hp _ _ _ _ 0 ha hb (by decide), same_half hp _ _ _ _ 1 ha hb (by decide),
    mixed_half hp _ _ _ _ ha hb, mul_add, mul_add, add_zero, add_zero]

end Four.WeightFour
