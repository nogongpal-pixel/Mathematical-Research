import Reservoir

/-! Controlling partitions with few ones and a large part by an injection
into partitions of weight at most n, tagged by the old number of ones. -/

noncomputable section
open Finset
namespace Hook

def big (M : ℕ) (S : Finset ℕ) (n L K : ℕ) : Finset (Multiset ℕ) := by
  classical
  exact (parts M S n).filter fun x => x.count 1 < L ∧ ∃ k ∈ x, K < k

variable {M : ℕ} {S : Finset ℕ} {n L K : ℕ} {x : Multiset ℕ}

theorem mem_big :
    x ∈ big M S n L K ↔ x ∈ parts M S n ∧ x.count 1 < L ∧ ∃ k ∈ x, K < k := by
  classical
  rw [big, mem_filter]

private def pick (K : ℕ) (x : Multiset ℕ) : ℕ := by
  classical
  exact if h : ∃ k ∈ x, K < k then h.choose else 0

private theorem pick_spec (h : x ∈ big M S n L K) :
    pick K x ∈ x ∧ K < pick K x := by
  classical
  have he := (mem_big.mp h).2.2
  rw [pick, dif_pos he]
  exact he.choose_spec

private theorem pick_sum (h : x ∈ big M S n L K) :
    pick K x + (x.erase (pick K x)).sum = n := by
  rw [← Multiset.sum_cons, Multiset.cons_erase (pick_spec h).1]
  exact Int.ofNat_inj.mp (mem_parts.mp (mem_big.mp h).1).1

private def replacePart (K : ℕ) (x : Multiset ℕ) (j : ℕ) : Multiset ℕ :=
  x.erase (pick K x) + Multiset.replicate j 1

private theorem replace_mem (h1 : allowed M S 1) (h : x ∈ big M S n L K)
    {j : ℕ} (hj : j < K) : replacePart K x j ∈ pool M S n := by
  apply mem_pool.mpr
  unfold replacePart
  constructor
  · rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    have := pick_sum h
    have := (pick_spec h).2
    omega
  · intro b hb
    rcases Multiset.mem_add.mp hb with hb | hb
    · exact (mem_parts.mp (mem_big.mp h).1).2 b (Multiset.mem_of_mem_erase hb)
    · rwa [(Multiset.mem_replicate.mp hb).2]

private theorem replace_ones (hK : 1 ≤ K) (h : x ∈ big M S n L K) (j : ℕ) :
    (replacePart K x j).count 1 = x.count 1 + j := by
  have hk : 1 ≠ pick K x := (lt_of_le_of_lt hK (pick_spec h).2).ne
  rw [replacePart, Multiset.count_add, Multiset.count_erase_of_ne hk,
    Multiset.count_replicate_self]

-- Keep elaboration from expanding the underlying finite set of all partitions.
attribute [local irreducible] big

theorem big_bound {M : ℕ} {S : Finset ℕ} (n L K : ℕ) (h1 : allowed M S 1) (hK : 1 ≤ K) :
    (big M S n L K).card * K ≤ (pool M S n).card * L := by
  suffices #(big M S n L K ×ˢ range K) ≤ #(pool M S n ×ˢ range L) by
    simpa only [card_product, card_range] using this
  apply card_le_card_of_injOn (fun y => (replacePart K y.1 y.2, y.1.count 1))
  · rintro ⟨x, j⟩ hx
    obtain ⟨hx, hj⟩ := mem_product.mp hx
    exact mem_product.mpr ⟨replace_mem h1 hx (mem_range.mp hj),
      mem_range.mpr (mem_big.mp hx).2.1⟩
  · rintro ⟨x, i⟩ hx ⟨y, j⟩ hy he
    have hx' : x ∈ big M S n L K := (mem_product.mp hx).1
    have hy' : y ∈ big M S n L K := (mem_product.mp hy).1
    have hxy : replacePart K x i = replacePart K y j := congrArg Prod.fst he
    have hc : x.count 1 = y.count 1 := congrArg Prod.snd he
    have hij : i = j := by
      have h := congrArg (Multiset.count 1) hxy
      rw [replace_ones hK hx', replace_ones hK hy', hc] at h
      exact Nat.add_left_cancel h
    subst j
    have hrest : x.erase (pick K x) = y.erase (pick K y) := add_right_cancel hxy
    have hpart : pick K x = pick K y := by
      have h := pick_sum hx'
      rw [hrest, ← pick_sum hy'] at h
      exact Nat.add_right_cancel h
    have hxy' : x = y := by
      calc
        _ = pick K x ::ₘ x.erase (pick K x) := (Multiset.cons_erase (pick_spec hx').1).symm
        _ = pick K y ::ₘ y.erase (pick K y) := by rw [hrest, hpart]
        _ = y := Multiset.cons_erase (pick_spec hy').1
    rw [hxy']

end Hook
