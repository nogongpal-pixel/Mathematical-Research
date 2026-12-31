module

public import MirrorPeriods.Triangles.Diagonal
public import Mathlib.Data.Nat.GCD.Basic

/-!
# Sharpness at coprime integer pairs
-/

@[expose] public section
namespace MirrorPeriods.Triangles

open Multiset

variable {a b k m r n : ℕ}

def rectangle (hr : 0 < r) (hn : n = m*r) : n.Partition where
  parts := replicate m r
  parts_pos := by
    intro i hi
    exact (mem_replicate.mp hi).2.symm ▸ hr
  parts_sum := by
    rw [sum_replicate,smul_eq_mul,hn]


@[simp] theorem rect_squares (hr : 0 < r) (hn : n = m*r) :
    squares (rectangle hr hn).parts = (m:ℤ) * (r:ℤ)^2 := by
  simp [squares,rectangle]

theorem rect_top (hr : 0 < r) (hn : n = m*r) (hm : 0 < m) :
    largest (rectangle hr hn).parts = r := by
  apply le_antisymm
  · exact largest_le.mpr fun _ h => (mem_replicate.mp h).2.le
  exact le_largest (mem_replicate.mpr ⟨hm.ne',rfl⟩)

theorem side_sharp (ha : 3 ≤ a) (hb : b+1 = a*(a-1)) :
    a.Coprime b ∧ count a b < count a (b+a) := by
  have ha' : 1 ≤ a := by omega
  have ht : a ≤ b := by nlinarith [Nat.sub_add_cancel ha']
  have he : b+a = (a+1)*(a-1) := by nlinarith [Nat.sub_add_cancel ha']
  constructor
  · apply (@Nat.coprime_mul_iff_left a (a-1) b).mp _ |>.1
    rw [← hb,Nat.coprime_self_add_left]
    exact Nat.coprime_one_left _
  classical
  apply Fintype.card_lt_of_injective_not_surjective _ (extend_injective ha' ht)
  have hr : 0 < a-1 := by omega
  have h : Admissible (onePart a ha') (rectangle hr he) := by
    constructor <;> simp only [onePart, squares_singleton, largest_singleton, rect_squares,
      rect_top _ _ (Nat.succ_pos a)]
    · rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_sub ha',Nat.cast_one]
      have h₁ : (b:ℤ)+1 = a*((a:ℤ)-1) := by
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub ha'] using
          congrArg (Nat.cast : ℕ → ℤ) hb
      nlinarith only [h₁,congrArg (fun x : ℤ => (a:ℤ)*x) h₁]
    all_goals omega
  intro hs
  obtain ⟨z,hz⟩ := hs ⟨⟨_,_⟩,h⟩
  have hi := (Pairs.project hz).2
  change a ::ₘ z.val.2.parts = replicate (a+1) (a-1) at hi
  have hh := (mem_replicate.mp (hi ▸ mem_cons_self a z.val.2.parts : a ∈ replicate (a+1) (a-1))).2
  omega

theorem outlier (hk : 1 < k) (ha : a = (k+1)^2) :
    ∃ z : Pairs a (a+k), largest z.val.1.parts < a ∧ largest z.val.2.parts < a := by
  have ht : k+2 ≤ a := by nlinarith
  have hu : 1 ≤ a := by omega
  have hr : a = (k+1)*(k+1) := ha.trans (sq _)
  have he : a+k = a-1+(k+1) := by omega
  have ht' : 0 < a-1 := by omega
  have h : Admissible (rectangle (Nat.succ_pos k) hr)
      (putPart ht' (onePart (k+1) (Nat.succ_pos _)) he) := by
    constructor <;> simp only [onePart, putPart, squares_cons, largest_cons, largest_singleton,
      squares_singleton, rect_squares, rect_top _ _ (Nat.succ_pos k)]
    · simp only [Nat.cast_add, Nat.cast_succ, Nat.cast_sub hu]
      have h₁ : (a:ℤ) = ((k:ℤ)+1)^2 := by exact_mod_cast ha
      rw [h₁]
      ring
    all_goals omega
  refine ⟨⟨⟨_,_⟩,h⟩,?_,?_⟩
  · exact (rect_top (Nat.succ_pos k) hr (Nat.succ_pos k)).trans_lt (by omega)
  simp only [onePart, largest_cons, largest_singleton]
  omega

/-- For every difference at least two, taking one step earlier fails. -/
theorem diagonal_sharp (hk : 1 < k) (ha : a = (k+1)^2) :
    a.Coprime (a+k) ∧ count (a+k) (a+k+k) < count a (a+k) := by
  have hp : 0 < k := Nat.zero_lt_of_lt hk
  have w := in_range hp ha.ge
  constructor
  · rw [Nat.coprime_self_add_right, ha]
    apply Nat.Coprime.pow_left
    rw [Nat.coprime_self_add_left]
    exact Nat.coprime_one_left _
  classical
  obtain ⟨z,hx,hy⟩ := outlier hk ha
  have hn : ¬Function.Surjective (faces w) := by
    intro hs
    exact ((faces_iff w z).mp (hs z)).elim hx.ne hy.ne
  have hd := Fintype.card_lt_of_injective_not_surjective _ (faces_inj w) hn
  rw [Fintype.card_sum] at hd
  have h₁ : k*(k-1) ≤ a := (Nat.mul_le_mul_left k (Nat.sub_le k 1)).trans
    (by rw [← sq]; exact w.square)
  obtain ⟨hc,hf⟩ := counts_step hp w.twice h₁
  rw [diagonal_count hp (by omega : (k+1)^2 < a+k),hc,hf,ite_eq_right hk.ne',add_zero]
  exact hd

end MirrorPeriods.Triangles
