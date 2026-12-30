module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Independent binary choices

The lowest sign is negative and the highest is positive. Each of the
n intermediate signs is free. Partial sums of signed powers of two have
unique representations once the signs are fixed.
-/

@[expose] public section
open Finset

namespace MirrorPeriods.Walk
abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Digits (n : ℕ) := Fin (n+2)

variable {n : ℕ}

def code (c : Fin n → ℤ) : ℤ := ∑ i, (2:ℤ)^i.val * c i

theorem code_cons (c : Fin (n+1) → ℤ) :
    code c = c 0 + 2 * code (fun i : Fin n => c i.succ) := by
  rw [code, Fin.sum_univ_succ]
  simp [code, pow_succ', mul_sum, mul_assoc]

theorem code_unique {c d : Fin n → ℤ} (h : ∀ i, -1 ≤ c i - d i ∧ c i - d i ≤ 1)
    (he : code c = code d) : c = d := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    rw [code_cons, code_cons] at he
    have h0 := h 0
    have htail := ih (c := fun i => c i.succ) (d := fun i => d i.succ) (fun i => h i.succ) (by omega)
    exact funext (Fin.cases (by omega) (fun i => congrFun htail i))

theorem total_pow (m : ℕ) : ∑ i : Fin m, (2:ℤ)^i.val = 2^m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, pow_succ]
    omega

/-- A true bit means that the corresponding triangle is reflected. -/
def flips (b : Bits n) : Bits (n+2) := Fin.snoc (Fin.cons true b) false

theorem flips_zero (b : Bits n) : flips b 0 = true := by
  change flips b (0 : Fin (n+1)).castSucc = true
  rw [flips, Fin.snoc_castSucc, Fin.cons_zero]

theorem flips_top (b : Bits n) : flips b (Fin.last (n+1)) = false := by simp [flips]

theorem flips_mid (b : Bits n) (i : Fin n) : flips b i.succ.castSucc = b i := by
  rw [flips, Fin.snoc_castSucc, Fin.cons_succ]

def weight (b : Bits n) (i : Digits n) : ℤ :=
  if flips b i then -(2:ℤ)^i.val else (2:ℤ)^i.val

def upper (b : Bits n) (i : Digits n) : ℤ :=
  if flips b i then 0 else (2:ℤ)^i.val

def lower (b : Bits n) (i : Digits n) : ℤ :=
  if flips b i then (2:ℤ)^i.val else 0

theorem lower_nonneg (b : Bits n) (i : Digits n) : 0 ≤ lower b i :=
  iteInduction (fun _ => by positivity) (fun _ => le_rfl)

def A (b : Bits n) : ℤ := ∑ i, upper b i
def B (b : Bits n) : ℤ := ∑ i, lower b i
def T (n : ℕ) : ℤ := 2^(n+2) - 1

theorem total (b : Bits n) : A b + B b = T n := by
  rw [A, B, ← sum_add_distrib, T, ← total_pow]
  exact sum_congr rfl fun i _ => by simp [upper, lower, ite_add_ite]

theorem B_pos (b : Bits n) : 0 < B b := by
  refine sum_pos' (fun i _ => lower_nonneg b i) ⟨0, mem_univ _, ?_⟩
  simp [lower, flips_zero]

theorem B_lt_A (b : Bits n) : B b < A b := by
  have hu : B b ≤ 2^(n+1) - 1 := by
    rw [B, Fin.sum_univ_castSucc, ← total_pow]
    simp only [lower, flips_top, Bool.false_eq_true, ite_false, add_zero, Fin.val_castSucc]
    refine sum_le_sum fun i _ => ?_
    exact iteInduction (motive := fun x : ℤ => x ≤ 2^i.val)
      (fun _ => le_rfl) (fun _ => by positivity)
  have ht := total b
  rw [T, pow_succ _ (n+1)] at ht
  omega

theorem B_code (b : Bits n) :
    B b = code (fun i => if flips b i then 1 else 0) := by
  simp [B, code, lower, mul_ite]

theorem B_injective : Function.Injective (@B n) := by
  intro b c he
  rw [B_code, B_code] at he
  have h := code_unique (fun i => by grind) he
  funext i
  have ht := congrFun h i.succ.castSucc
  simp only [flips_mid] at ht
  grind only

theorem upper_nonneg (b : Bits n) (i : Digits n) : 0 ≤ upper b i :=
  iteInduction (fun _ => le_rfl) (fun _ => by positivity)

theorem A_pos (b : Bits n) : 0 < A b := (B_pos b).trans (B_lt_A b)

theorem weight_zero (b : Bits n) : weight b 0 = -1 := by simp [weight, flips_zero]

theorem weight_diff (b : Bits n) (i : Digits n) : weight b i = upper b i - lower b i := by
  simp [weight, upper, lower, ite_sub_ite]

theorem binary_unique (b : Bits n) {c d : Digits n → ℤ}
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1)
    (he : ∑ i, weight b i * c i = ∑ i, weight b i * d i) : c = d := by
  let ed (f : Digits n → ℤ) := fun i => if flips b i then -f i else f i
  have eh (f : Digits n → ℤ) : code (ed f) = ∑ i, weight b i * f i := by
    simp [code, ed, weight, ite_mul, mul_ite]
  rw [← eh, ← eh] at he
  have he' := code_unique (fun i => by grind) he
  funext i
  have h := congrFun he' i
  grind only

end MirrorPeriods.Walk
