import QProof.TailCert
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace QProof.Tail

open Finset

/-- Exact numerator recurrence of the residual series. -/
def B (n s : ℕ) := (run 0 n s).b₀

theorem B_init (n : ℕ) : B n 0 = 1 ∧ B n 1 = 1 ∧ B n 2 = 2 := ⟨rfl, rfl, rfl⟩

theorem B_step (n s : ℕ) :
    B n (s+3) = B n (s+2) + (s+2)^2 * B n (s+1) + 2*n*(s+2)*(s+1)*B n s := rfl

private theorem state_values (m n s : ℕ) :
    (run m n s).b₀ = B n s ∧
    (run m n s).b₁ = B n (s+1) ∧
    (run m n s).b₂ = B n (s+2) ∧
    (run m n s).choose = m.choose s ∧
    0 < (run m n s).den := by
  induction s with
  | zero => exact ⟨rfl, rfl, rfl, by simp [run, init], Nat.zero_lt_one⟩
  | succ s ih =>
    simp only [run, step, ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, B_step, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos s)]
    exact ⟨trivial, trivial, trivial, trivial, Nat.mul_pos ih.2.2.2.2 (le_max_right _ 1)⟩

/-- Exact rational value T_w from the Fourier estimate, written over a
common denominator for both terms. -/
def Tq (m n w : ℕ) : ℚ := (T m n w : ℚ) / (8 * (H m : ℚ)^w * k w)

def term (m n s : ℕ) : ℚ :=
  Tq m n (m-s) * (m.choose s : ℚ) * (B n s : ℚ) / (2*(n : ℚ))^s

def V (m n : ℕ) : ℚ := ∑ s ∈ range (m+1), term m n s

private theorem H_pos (m : ℕ) : 0 < H m := by
  simp [H, l₂]
  split <;> decide

private theorem term_scale (m n s : ℕ) (hn : 0 < n) (hs : s ≤ m) :
    term m n s * (2*(n : ℚ))^s * 8 * (H m : ℚ)^m * k (m-s) =
      (T m n (m-s) : ℚ) * (H m : ℚ)^s * B n s * m.choose s := by
  have hp := H_pos m
  have hk : 0 < k (m-s) := le_max_right _ 1
  unfold term Tq
  rw [show (H m : ℚ)^m = (H m : ℚ)^(m-s) * (H m : ℚ)^s from
      (congrArg ((H m : ℚ) ^ ·) (Nat.sub_add_cancel hs).symm).trans
        (pow_add (H m : ℚ) (m-s) s)]
  field_simp

private theorem state_scale (m n s : ℕ) (hn : 0 < n) (hs : s ≤ m+1) :
    ((run m n s).num : ℚ) * (2*(n : ℚ)) =
      (∑ i ∈ range s, term m n i) * (2*(n : ℚ))^s * 8 * (H m : ℚ)^m * (run m n s).den := by
  induction s with
  | zero => simp [run, init]
  | succ s ih =>
    have h := state_values m n s
    have sc := term_scale m n s hn (Nat.le_of_succ_le_succ hs)
    have old := ih (Nat.le_of_succ_le hs)
    simp only [run, step, h.1, h.2.2.2.1, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, sum_range_succ, pow_succ]
    rw [old, ← sc]
    ring


private theorem V_eq (m n : ℕ) (hn : 0 < n) :
    V m n = ((run m n (m+1)).num : ℚ) /
      (((run m n (m+1)).den : ℚ) * 8 * (H m : ℚ)^m * (2*(n : ℚ))^m) := by
  have hp := H_pos m
  have hd := (state_values m n (m+1)).2.2.2.2
  have sc := state_scale m n (m+1) hn le_rfl
  apply (eq_div_iff (by positivity)).2
  apply mul_right_cancel₀ (show (2 : ℚ) * n ≠ 0 by positivity)
  rw [sc, pow_succ, V]
  ring

theorem rational_of_scaled (m n : ℕ) (hn : 0 < n) (h : bound m n) :
    (m : ℚ)^3 * (V m n)^2 < 4 := by
  have hp := H_pos m
  have hd := (state_values m n (m+1)).2.2.2.2
  rw [V_eq m n hn, div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
  exact_mod_cast (show m^3 * (run m n (m+1)).num^2 <
      4 * ((run m n (m+1)).den * 8 * (H m)^m * (2*n)^m)^2 from h)

/-- Agreement with the large-index formula from the paper. -/
theorem Tq_large (m n w : ℕ) (hw : 4 ≤ w) :
    Tq m n w =
      (((l₂ m : ℚ)/2)^3 * (21/(5 * (l₂ m : ℚ)))^w + 16384 * ((1:ℚ)/8)^w) /
      ((w-3 : ℕ) : ℚ) := by
  have hp : 0 < l₂ m := by unfold l₂; split <;> decide
  have hk : 0 < w-3 := by omega
  have ht : T m n w = (l₂ m)^3 * 168^w + (8 * 16384) * (5 * l₂ m)^w := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hw
    rw [Nat.add_comm 4 s]
    rfl
  simp only [Tq, ht, k, max_eq_left (show 1 ≤ w-3 from hk), H, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, show (168:ℚ) = 8*21 by ring, show (40:ℚ) = 8*5 by ring,
    mul_pow, div_pow, one_pow]
  field_simp
  ring

theorem Tq_small (m n : ℕ) :
    Tq m n 0 = 7 * (n:ℚ)^3 ∧ Tq m n 1 = 8 * (n:ℚ)^2 ∧
    Tq m n 2 = 13 * (n:ℚ) ∧ Tq m n 3 = 2 * (n:ℚ) := by
  have hp := H_pos m
  simp only [Tq, T, show k 0 = 1 by rfl, show k 1 = 1 by rfl,
    show k 2 = 1 by rfl, show k 3 = 1 by rfl, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one, pow_zero, pow_one, mul_one]
  exact ⟨mul_div_cancel_left₀ _ (by positivity), mul_div_cancel_left₀ _ (by positivity),
    mul_div_cancel_left₀ _ (by positivity), mul_div_cancel_left₀ _ (by positivity)⟩

/-- The 294 rational inequalities in the Fourier tail bound with
the original T used in the manuscript and s = m − w. -/
theorem rational_tail_bound (m : ℕ) (hm : 7 ≤ m) (hu : m ≤ 300) :
    (m : ℚ)^3 * V m (max 100 m)^2 < 4 :=
  rational_of_scaled m (n₀ m) (lt_of_lt_of_le (by decide : 0 < 100) (le_max_left _ _))
    (scaled_tail_bound m hm hu)

end QProof.Tail
