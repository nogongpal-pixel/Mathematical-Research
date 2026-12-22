import Reservoir

/-! Two finite counting estimates for bounded part sizes and multiplicities. -/

noncomputable section
open Finset
namespace Hook

private theorem bound_aux {M : ℕ} {S : Finset ℕ} (n k : ℕ) (hk : 0 < k)
    (B : Finset (Multiset ℕ × ℕ))
    (data : ∀ p ∈ B, p.1.sum = n ∧ (∀ j ∈ p.1, allowed M S j) ∧ p.2 ≤ p.1.count k) :
    B.card ≤ (pool M S n).card := by
  let f := fun p : Multiset ℕ × ℕ => p.1 - Multiset.replicate p.2 k
  have recover : ∀ p ∈ B, f p + Multiset.replicate p.2 k = p.1 := by
    intro p hp
    exact Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp (data p hp).2.2)
  have weight : ∀ p ∈ B, (f p).sum + p.2 * k = n := by
    intro p hp
    have he := congrArg Multiset.sum (recover p hp)
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at he
    exact he.trans (data p hp).1
  apply card_le_card_of_injOn f
  · intro p hp
    change p ∈ B at hp
    change f p ∈ pool M S n
    have ha := (data p hp).2.1
    rw [mem_pool]
    refine ⟨(Nat.le_add_right (f p).sum (p.2 * k)).trans_eq (weight p hp), ?_⟩
    exact fun i hi => ha i (Multiset.mem_of_le (Multiset.sub_le_self p.1 (Multiset.replicate p.2 k)) hi)
  · intro p hp q hq he
    change p ∈ B at hp
    change q ∈ B at hq
    have h1 := weight p hp
    rw [he] at h1
    have hj := Nat.mul_right_cancel hk (Nat.add_left_cancel (h1.trans (weight q hq).symm))
    exact Prod.ext (by rw [← recover p hp, ← recover q hq, he, hj]) hj

/-- If k has multiplicity at least L, removing j copies for 0 ≤ j < L
    gives distinct elements of the cumulative family. The remaining
    weight determines j, so the original partition can be recovered. -/
theorem many_bound {M : ℕ} {S : Finset ℕ} (n k L : ℕ) (hk : 0 < k) :
    ((parts M S n).filter fun x => L ≤ x.count k).card * L ≤ (pool M S n).card := by
  let A := (parts M S n).filter fun x => L ≤ x.count k
  let B := A ×ˢ range L
  have hb : B.card = A.card * L := by rw [card_product, card_range]
  rw [← hb]
  apply bound_aux n k hk B
  intro p hp
  simp only [B, A, mem_product, mem_range, mem_filter, mem_parts] at hp
  exact ⟨by omega, hp.1.1.2, hp.2.le.trans hp.1.2⟩

/-- Bounded sizes and bounded multiplicities bound the total weight. -/
theorem few_sizes (K L : ℕ) (x : Multiset ℕ) (hx : ∀ j ∈ x, j ≤ K)
    (hf : ∀ j ∈ x, x.count j < L) : x.sum ≤ (K+1)*K*L := by
  have hs : x.toFinset ⊆ range (K+1) :=
    fun j hj => mem_range.mpr (Nat.lt_succ_of_le (hx j (Multiset.mem_toFinset.mp hj)))
  have hc : x.toFinset.card ≤ K+1 := (card_le_card hs).trans_eq (card_range _)
  have hm := sum_le_card_nsmul x.toFinset x.count L
    (fun j hj => (hf j (Multiset.mem_toFinset.mp hj)).le)
  rw [Multiset.toFinset_sum_count_eq, smul_eq_mul] at hm
  have hw := Multiset.sum_le_card_nsmul x K hx
  rw [smul_eq_mul] at hw
  calc
    x.sum ≤ x.card * K := hw
    _ ≤ ((K+1) * L) * K := Nat.mul_le_mul_right K (hm.trans (Nat.mul_le_mul_right _ hc))
    _ = (K+1)*K*L := by ring

end Hook
