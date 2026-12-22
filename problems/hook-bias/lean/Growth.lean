import Many
import Large
import Normal

/-! A cumulative counting argument for arbitrary allowed parts containing one. -/

noncomputable section
open Finset Filter
namespace Hook

variable {M : ℕ} {S : Finset ℕ}

theorem growth_bound (h1 : allowed M S 1) (L : ℕ) (hL : 0 < L) :
    ∀ᶠ n : ℕ in atTop, (L:ℝ) * pCount M S n ≤ 3 * partSum (pCount M S) n := by
  let K := L*L
  let H := L*K
  have hK : 0 < K := Nat.mul_pos hL hL
  filter_upwards [eventually_gt_atTop ((K+1)*K*H)] with n hn
  let P := (pool M S n).card
  let F := parts M S n
  let A := F.filter fun x => L ≤ x.count 1
  let B := big M S n L K
  let C := fun k : ℕ => F.filter fun x => H ≤ x.count (k+1)
  let E := (range K).biUnion C
  have sub : F ⊆ A ∪ B ∪ E := by
    intro x hx
    by_cases h : L ≤ x.count 1
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,h⟩))
    by_cases g : ∃ k ∈ x, K < k
    · exact mem_union_left _ (mem_union_right _ (mem_big.mpr ⟨hx,by omega,g⟩))
    have hsmall : ∀ j ∈ x, j ≤ K :=
      fun j hj => le_of_not_gt (fun hh => g ⟨j,hj,hh⟩)
    obtain ⟨hz,hxall⟩ := mem_parts.mp hx
    have he : ∃ j ∈ x, H ≤ x.count j := by
      by_contra hf
      have := few_sizes K H x hsmall (fun j hj => lt_of_not_ge fun h => hf ⟨j,hj,h⟩)
      omega
    obtain ⟨j,hj,hc⟩ := he
    have := (hxall j hj).1
    have := hsmall j hj
    exact mem_union_right _ (mem_biUnion.mpr ⟨j-1,mem_range.mpr (by omega),
      mem_filter.mpr ⟨hx,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)]⟩⟩)
  have ha : A.card * L ≤ P := many_bound n 1 L (by decide)
  have hb : B.card * L ≤ P :=
    Nat.le_of_mul_le_mul_right (by rw [Nat.mul_assoc]; exact big_bound n L K h1 hK) hL
  have hc : E.card * L ≤ P := by
    apply Nat.le_of_mul_le_mul_right _ hK
    rw [Nat.mul_assoc]
    calc
      _ ≤ (∑ k ∈ range K, (C k).card) * H := Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ k ∈ range K, (C k).card * H := sum_mul _ _ _
      _ ≤ ∑ _ ∈ range K, P := sum_le_sum fun k _ => many_bound n (k+1) H (by omega)
      _ = P * K := by simp [mul_comm]
  have hf : F.card ≤ A.card + B.card + E.card :=
    (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le A B) _))
  have htot : L * F.card ≤ 3 * P := by
    rw [mul_comm]
    apply (Nat.mul_le_mul_right L hf).trans
    rw [add_mul,add_mul]
    omega
  rw [← pool_card]
  unfold pCount
  exact_mod_cast htot

lemma base_pos (M : ℕ) (S : Finset ℕ) : 0 < pCount M S 0 := by
  have h : (0 : Multiset ℕ) ∈ parts M S 0 := mem_parts.mpr (by simp)
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨_,h⟩)

theorem growth (h1 : allowed M S 1) :
    Tendsto (fun n : ℕ => pCount M S n / partSum (pCount M S) n) atTop (nhds 0) :=
  small_of_bound (pCount_valid h1) (base_pos _ _) (growth_bound h1)

end Hook
