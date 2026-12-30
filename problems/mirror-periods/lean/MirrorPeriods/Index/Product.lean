module

public import MirrorPeriods.Index.Formulas
public import Mathlib.Tactic.LinearCombination

/-!
# An integral product relation for each shorter list (Esser–Totaro, Proposition 4.1)
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {x w : ℤ} {v : State}

theorem exact_succ (e k : ℕ) :
    exactState e (k+1) = step (exactState (e+1) k) (syl e) := by
  simp only [exactState, sequence_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem transfer (hw : (next x-1)*v.g*v.t-1 = v.P*w) :
    x * ((x-1)*(step v x).g*(step v x).t-1) =
      (step v x).P * ((x-1)^2*(step v x).g + w) := by
  simp only [next, step, extra] at hw ⊢
  linear_combination x*(1+(x-1)^2*v.t)*hw

theorem divisible (hw : (next x-1)*v.g*v.t-1 = v.P*w) (h : v.P ≡ 1 [ZMOD x]) :
    x ∣ (x-1)^2*(step v x).g + w := by
  obtain ⟨l, hl⟩ := Int.modEq_iff_dvd.mp h.symm
  refine ⟨(x-1)^2*extra v.t x*v.g - (x^2-3*x+3) + (x-1)*v.g*v.t - l*w, ?_⟩
  simp only [next, step] at hw ⊢
  linear_combination -hw - w*hl

theorem step_product (hx : x ≠ 0) (hw : v.P ∣ (next x-1)*v.g*v.t-1)
    (h : v.P ≡ 1 [ZMOD x]) :
    (step v x).P ∣ (x-1)*(step v x).g*(step v x).t-1 := by
  obtain ⟨w, hw⟩ := hw
  obtain ⟨s, hs⟩ := divisible hw h
  refine ⟨s, mul_left_cancel₀ hx ?_⟩
  rw [transfer hw, hs, mul_left_comm]

theorem syl_ge (e : ℕ) : 2 ≤ syl e := by
  induction e with
  | zero => decide
  | succ e ih =>
    have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ syl e - 1 by omega)
      (show 0 ≤ syl e by omega)
    rw [syl, next]
    omega

theorem product (e k : ℕ) : (exactState e k).P ∣
    (syl e-1)*(exactState e k).g*(exactState e k).t-1 := by
  induction k generalizing e with
  | zero => simp [exactState, sequence, initial]
  | succ k ih =>
    rw [exact_succ]
    refine step_product (by have := syl_ge e; omega) (ih (e+1)) ?_
    have h : syl (e+1) ≡ 1 [ZMOD syl e] := by
      simp [syl, next, Int.ModEq]
    exact (state_one h k).prod

end MirrorPeriods.Index
