module

public import MirrorPeriods.Index.Shorter
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Uniform bounds for the two alternating sums
-/

@[expose] public section
namespace MirrorPeriods.Index

structure Bounds (x : ℤ) (v : State) : Prop where
  input : 2 ≤ x
  P : 1 ≤ v.P
  t : 1 ≤ v.t
  g : 1 ≤ v.g
  upper : v.t ≤ v.P
  upper' : v.g ≤ v.P
  forward : (x-1)*v.P ≤ x*v.t
  backward : (next x-1)*v.P + 1 ≤ next x*v.g

variable {x : ℤ} {v : State}

theorem next_ge (x : ℤ) : x ≤ next x := by
  unfold next
  linarith only [sq_nonneg (x-1)]

theorem Bounds.weaken (h : Bounds (next x) v) :
    (next x-1)*v.P + 1 ≤ next x*v.g := by
  linarith only [h.backward, mul_le_mul_of_nonneg_right (next_ge (next x))
    (sub_nonneg.mpr h.upper')]

theorem Bounds.shift (h : Bounds (next x) v) (hx : 2 ≤ x) :
    (next x-1)*(step v x).P + 1 ≤ next x*(step v x).g := by
  have hx' : 0 < x := by omega
  have hy : 0 < extra v.t x := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (sq_nonneg _) (show 0 < v.t from h.t).le)
  have hs := mul_le_mul_of_nonneg_left h.weaken (mul_pos hx' hy).le
  have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.t
    (sq_nonneg (x-1))) hx'.le
  simp only [step, next, extra] at hs ⊢
  linarith only [hs, hb]

theorem Bounds.advance (h : Bounds (next x) v) (hx : 2 ≤ x) : Bounds x (step v x) := by
  have hy : 0 < extra v.t x := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (sq_nonneg _) (show 0 < v.t from h.t).le)
  have hx' : 0 < x := by omega
  have hP : 0 < v.P := h.P
  have hG : 0 < v.g := h.g
  have ht := mul_le_mul_of_nonneg_left (show 1 ≤ extra v.t x from hy) hP.le
  have hg := mul_le_mul_of_nonneg_left
    (show 1 ≤ extra v.t x * v.g from mul_pos hy hG) hx'.le
  refine ⟨hx, mul_pos (mul_pos hP hx') hy, ?_, ?_, ?_, ?_, ?_, h.shift hx⟩
  all_goals simp only [step]
  · exact le_add_of_le_of_nonneg h.t (mul_nonneg (mul_pos hP hy).le (by omega))
  · linarith only [hg]
  · linarith only [ht, h.upper]
  · linarith only [hx, mul_le_mul_of_nonneg_left h.upper' (mul_pos hx' hy).le]
  linarith only [mul_pos hx' (show 0 < v.t from h.t)]

theorem bounds (e k : ℕ) : Bounds (syl e) (exactState e k) := by
  induction k generalizing e with
  | zero =>
    exact ⟨syl_ge e, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
      by simp [exactState, sequence, initial], by simp [exactState, sequence, initial]⟩
  | succ k ih =>
    rw [exact_succ]
    exact (ih (e+1)).advance (syl_ge e)

theorem Bounds.w {w : ℤ} (h : Bounds x v) (hw : (x-1)*v.g*v.t-1 = v.P*w) :
    0 ≤ w ∧ w ≤ (x-1)*v.P := by
  have hz : 0 < x-1 := by linarith [h.input]
  have h₁ : 0 < (x-1)*v.g*v.t := mul_pos (mul_pos hz h.g) h.t
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul h.upper' h.upper
    (show 0 < v.t from h.t).le (show 0 < v.P from h.P).le) hz.le
  constructor <;> apply Int.le_of_mul_le_mul_left _ (show 0 < v.P from h.P)
  all_goals linarith only [hw, h₁, h₂]

end MirrorPeriods.Index
