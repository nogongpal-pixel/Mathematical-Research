import Four.TowerExtra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
namespace Four.Tower.Centered
open Finset

/-- The three centered factorial rows, in the order of the paper's table. -/
inductive Kind | VII | IX | VIII deriving DecidableEq

def height (m : ℕ) : ℚ := (m:ℚ)+1/2
def alpha : Kind → ℚ | .IX => 5 | _ => 3
def beta : Kind → ℚ | .VIII => 3 | _ => 1
def e₁ : Kind → ℚ | .IX => 1 | _ => -1
def e₂ : Kind → ℚ | .VIII => -1 | _ => 1

/-- Position k in a row of odd length 2m+1, with center at k=m. -/
def entry (j : Kind) (m k : ℕ) : ℚ :=
  match j with
  | .VII => rightSide (V L₀) (2*m+1) k
  | .IX => rightSide (X K₀) (2*m+1) k
  | .VIII => leftSide (X D₀) (2*m+1) k

def num (j : Kind) (m : ℕ) (s : ℚ) :=
  (s+alpha j*height m)*(s+1/2-beta j*height m)^2
def den (j : Kind) (m : ℕ) (s : ℚ) :=
  (s+1+e₁ j*height m)*(s+1+e₂ j*height m)^2

theorem entry_step (j : Kind) (m k : ℕ) (hk : k < 2*m) :
    entry j m (k+1) * den j m ((k:ℚ)-m) =
      entry j m k * num j m ((k:ℚ)-m) := by
  have hp := centered_quotients (2*m+1) (k+1) (by omega)
  have hn := centered_quotients (2*m+1) (2*m-(k+1)) (by omega)
  rcases hp with ⟨hv,hx,_⟩
  rcases hn with ⟨_,_,hy⟩
  simp only [adjacent,h] at hv hx hy
  have hk' : k+1 ≤ 2*m := by omega
  have hki : 2*m-(k+1)+1 = 2*m-k := by omega
  rw [hki] at hy
  rw [Nat.cast_sub hk'] at hy
  push_cast at hv hx hy
  cases j <;> simp only [entry,rightSide,leftSide,den,num,height,alpha,beta,e₁,e₂,
    Nat.add_sub_cancel]
  · linear_combination hv
  · linear_combination hx
  · linear_combination hy

theorem entry_ne (j : Kind) (m k : ℕ) (hk : k ≤ 2*m) : entry j m k ≠ 0 := by
  have hpos : 0 < 2*m+1 := by omega
  cases j with
  | VII => exact (entries_nonzero (2*m+1) (k+1) hpos (by omega)).1
  | IX => exact (entries_nonzero (2*m+1) (k+1) hpos (by omega)).2.1
  | VIII => exact (entries_nonzero (2*m+1) (2*m+1-1-k) hpos (by omega)).2.2

private theorem den_ne (j : Kind) (m k : ℕ) (hk : k < 2*m) :
    den j m ((k:ℚ)-m) ≠ 0 := by
  have hh : (k:ℚ)+1 ≤ 2*m := by exact_mod_cast (show k+1 ≤ 2*m by omega)
  have neg : (k:ℚ)-m+1-height m ≠ 0 := by unfold height; linarith
  have pos : (k:ℚ)-m+1+height m ≠ 0 := by unfold height; linarith [Nat.cast_nonneg (α := ℚ) k]
  cases j <;> simp only [den,e₁,e₂,neg_one_mul,one_mul,← sub_eq_add_neg] <;>
    exact mul_ne_zero (by assumption) (pow_ne_zero 2 (by assumption))

private theorem num_ne (j : Kind) (m k : ℕ) (hk : k < 2*m) :
    num j m ((k:ℚ)-m) ≠ 0 := by
  have step := entry_step j m k hk
  intro hz
  rw [hz, mul_zero] at step
  exact mul_ne_zero (entry_ne j m (k+1) (by omega)) (den_ne j m k hk) step

theorem positive_product (j : Kind) (m s : ℕ) (hs : s ≤ m) :
    entry j m (m+s) / entry j m m =
      ∏ t ∈ range s, num j m (t:ℚ) / den j m (t:ℚ) := by
  induction s with
  | zero => simp [entry_ne j m m (by omega)]
  | succ s ih =>
    have hh : m+s < 2*m := by omega
    have step := entry_step j m (m+s) hh
    have hd := den_ne j m (m+s) hh
    rw [Nat.cast_add, add_sub_cancel_left] at step hd
    rw [prod_range_succ, ← ih (by omega)]
    have H := entry_ne j m m (by omega)
    change entry j m (m+s+1) / _ = _
    field_simp
    exact step

theorem negative_product (j : Kind) (m s : ℕ) (hs : s ≤ m) :
    entry j m (m-s) / entry j m m =
      ∏ t ∈ range s, den j m (-(t:ℚ)-1) / num j m (-(t:ℚ)-1) := by
  induction s with
  | zero => simp [entry_ne j m m (by omega)]
  | succ s ih =>
    have hh : m-(s+1) < 2*m := by omega
    have step := entry_step j m (m-(s+1)) hh
    have hn := num_ne j m (m-(s+1)) hh
    have hi : ((m-(s+1):ℕ):ℚ)-m = -(s:ℚ)-1 := by
      rw [Nat.cast_sub hs, Nat.cast_succ]; ring
    rw [hi] at step hn
    rw [show m-(s+1)+1 = m-s by omega] at step
    rw [prod_range_succ, ← ih (by omega)]
    have H := entry_ne j m m (by omega)
    field_simp
    exact step.symm
end Four.Tower.Centered
