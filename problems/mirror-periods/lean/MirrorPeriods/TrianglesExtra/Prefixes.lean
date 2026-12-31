module

public import MirrorPeriods.Triangles.Obstruction

/-!
# Integer slopes and the largest-part sums of a partition
-/

@[expose] public section
noncomputable section
open Multiset
namespace MirrorPeriods.Triangles.ZM

def rest (L : Multiset ℕ) := L.erase (largest L)

def topSum (L : Multiset ℕ) : ℕ → ℤ
  | 0 => 0
  | k+1 => largest L + topSum (rest L) k

def attachPart (x : ℕ) (L : Multiset ℕ) := if x = 0 then L else x ::ₘ L

variable {L R : Multiset ℕ} {k l x y : ℕ}

theorem empty_pos : Positive 0 := by
  simp [Positive]

theorem positive_cons (hx : 0 < x) (hl : Positive L) : Positive (x ::ₘ L) := by
  intro i hi
  rcases mem_cons.mp hi with rfl | h
  · exact hx
  exact hl _ h

theorem attach_pos (hl : Positive L) (x : ℕ) : Positive (attachPart x L) := by
  rw [attachPart]; split
  · exact hl
  exact positive_cons (by omega) hl

theorem rest_pos (hl : Positive L) : Positive (rest L) := by
  exact fun i hi => hl i (mem_of_mem_erase hi)

theorem rest_top (L : Multiset ℕ) : largest (rest L) ≤ largest L := by
  exact largest_le.mpr fun _ h => le_largest (mem_of_mem_erase h)

@[simp] theorem rest_zero : rest 0 = 0 := by
  exact erase_zero _

theorem zero_of_top (hl : Positive L) (he : largest L = 0) : L = 0 := by
  by_contra h
  have hp := hl _ (largest_mem (hl.sum_pos h))
  omega

theorem attach_rest (hl : Positive L) : attachPart (largest L) (rest L) = L := by
  rw [attachPart]
  split
  · rename_i he; rw [zero_of_top hl he,rest_zero]
  exact cons_erase (largest_mem (lt_of_lt_of_le (by omega) (largest_le_sum L)))

theorem sum_attach (x : ℕ) (L : Multiset ℕ) : (attachPart x L).sum = x + L.sum := by
  rw [attachPart]; split
  · simp_all
  exact sum_cons _ _

theorem square_attach (x : ℕ) (L : Multiset ℕ) :
    squares (attachPart x L) = (x:ℤ)^2 + squares L := by
  rw [attachPart]; split
  · simp_all
  exact squares_cons _ _

theorem top_attach (h : largest L ≤ x) : largest (attachPart x L) = x := by
  rw [attachPart]; split
  · omega
  rw [largest_cons,max_eq_left h]

theorem rest_attach (hl : Positive L) (h : largest L ≤ x) : rest (attachPart x L) = L := by
  rw [rest,top_attach h,attachPart]
  split
  · rw [zero_of_top hl (by omega),erase_zero]
  exact erase_cons_head _ _

theorem sum_rest (hl : Positive L) : largest L + (rest L).sum = L.sum := by
  rw [← sum_attach,attach_rest hl]

theorem square_rest (hl : Positive L) : (largest L:ℤ)^2 + squares (rest L) = squares L := by
  rw [← square_attach,attach_rest hl]

theorem rest_card (hl : Positive L) (he : L ≠ 0) : (rest L).card + 1 = L.card := by
  rw [rest,card_erase_of_mem (largest_mem (hl.sum_pos he))]
  have h := mt card_eq_zero.mp he
  exact Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero h)

@[simp] theorem topSum_zero (L : Multiset ℕ) : topSum L 0 = 0 := by
  rfl

@[simp] theorem topSum_one (L : Multiset ℕ) : topSum L 1 = largest L := by
  simp [topSum]

@[simp] theorem empty_topSum (k : ℕ) : topSum 0 k = 0 := by
  induction k
  · rfl
  case succ ih => rw [topSum,largest_zero,rest_zero,ih]; simp

theorem topSum_attach (hl : Positive L) (h : largest L ≤ x) (k : ℕ) :
    topSum (attachPart x L) (k+1) = x + topSum L k := by
  rw [topSum,top_attach h,rest_attach hl h]

theorem topSum_all (hl : Positive L) (hk : L.card ≤ k) : topSum L k = L.sum := by
  induction k generalizing L
  · have he : L = 0 := card_eq_zero.mp (by omega)
    simp [he]
  case succ k ih =>
    by_cases h : L = 0
    · simp [h]
    have hc := rest_card hl h
    have hs := sum_rest hl
    rw [topSum,ih (rest_pos hl) (by omega)]
    omega

theorem topSum_inj (hl : Positive L) (hr : Positive R)
    (he : ∀ k, topSum L k = topSum R k) : L = R := by
  induction L using Multiset.strongInductionOn generalizing R
  case _ L ih =>
    have hx : largest L = largest R := by simpa using he 1
    by_cases he₀ : L = 0
    · exact he₀.trans (zero_of_top hr (by rw [← hx,he₀,largest_zero])).symm
    have hs : rest L < L := erase_lt.mpr (largest_mem (hl.sum_pos he₀))
    have hy : rest L = rest R := by
      apply ih _ hs (rest_pos hl) (rest_pos hr)
      intro k
      simpa only [topSum,hx,add_right_inj] using he (k+1)
    have hn := attach_rest hl
    rw [hx,hy,attach_rest hr] at hn
    exact hn.symm

theorem topSum_le (hl : Positive L) (k : ℕ) : topSum L k ≤ L.sum := by
  induction k generalizing L
  · rw [topSum]
    exact Int.natCast_nonneg _
  case succ k ih =>
    rw [topSum]
    have hs := sum_rest hl
    have hh := ih (rest_pos hl)
    omega

theorem topSum_single (x k : ℕ) : topSum {x} (k+1) = x := by
  rw [topSum,rest,largest_singleton]
  simp

end MirrorPeriods.Triangles.ZM
