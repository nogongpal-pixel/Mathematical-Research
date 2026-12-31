module

public import MirrorPeriods.IndexExtra.Budgets

/-!
# Products indexed by binary words along the backward orbit
-/

@[expose] public section
namespace MirrorPeriods.Index

open Polynomial

abbrev Word (k : ℕ) := Fin k → Bool

def wordProd {α : Type} [Monoid α] (f : ℕ → Bool → α) (j : ℕ) :
    (k : ℕ) → Word k → α
  | 0, _ => 1
  | k+1, u => f (j+1) (u 0) * wordProd f (j+1) k (fun i => u i.succ)

def bitP (e R i : ℕ) (x : Bool) : ℤ :=
  if x then (stage e R i).P else 1

noncomputable def bitPoly (c : ℤ) (e i : ℕ) (x : Bool) : ℤ[X] :=
  if x then (fraction c e i).p else (fraction c e i).den

def blank (k : ℕ) : Word k := fun _ => false

variable {c h : ℤ} {e j k R t : ℕ}

def wordCost (j k : ℕ) := 2*2^j*(2^k-1)

theorem wordCost_succ (j k : ℕ) :
    wordCost j (k+1) = 2^(j+1) + wordCost (j+1) k := by
  have h := Nat.sub_add_cancel (show 1 ≤ 2^k by exact one_le_pow₀ (by decide))
  have ht : 2^(k+1)-1 = 1+2*(2^k-1) := by
    rw [pow_succ]
    omega
  unfold wordCost
  rw [ht,pow_succ]
  ring

theorem word_weight (hc : |c| ≤ 8) (he : e ≤ 2) (hj : j+k ≤ t) (u : Word k) :
    Weight (rate t) (wordCost j k) (wordProd (bitPoly c e) j k u) := by
  induction k generalizing j with
  | zero => simpa [wordCost, wordProd] using Weight.one (rate t)
  | succ k ih =>
    rw [wordProd, wordCost_succ]
    apply Weight.mul _ (ih (by omega) _)
    obtain ⟨hp,_,hd⟩ := fraction_weight hc he (show j+1 ≤ t by omega)
    unfold bitPoly
    split <;> assumption

variable (hp : h ∣ c*(exactState e R).P+1)
  (hg : h ∣ charge (syl e) (exactState e R) * (exactState e R).g - 1)

include hp hg in
theorem word_unit (hj : j+k ≤ R) :
    InvertibleMod h
      (eval (charge (syl e) (exactState e R)) (wordProd (bitPoly c e) j k (blank k))) := by
  induction k generalizing j with
  | zero =>
    rw [wordProd, eval_one]
    exact ⟨1, by simp⟩
  | succ k ih =>
    rw [wordProd, eval_mul]
    exact (represents_stage hp hg (show j+1 ≤ R by omega)).unit.mul (ih (by omega))

include hp hg in
theorem word_eval (hj : j+k ≤ R) (u : Word k) :
    eval (charge (syl e) (exactState e R)) (wordProd (bitPoly c e) j k u) ≡
      eval (charge (syl e) (exactState e R)) (wordProd (bitPoly c e) j k (blank k)) *
      wordProd (bitP e R) j k u [ZMOD h] := by
  induction k generalizing j with
  | zero => simp [wordProd]
  | succ k ih =>
    rw [wordProd, wordProd, wordProd, eval_mul, eval_mul,
      mul_mul_mul_comm]
    apply Int.ModEq.mul _ (ih (by omega) _)
    change eval _ (bitPoly c e (j+1) (u 0)) ≡ eval _ (fraction c e (j+1)).den * _ [ZMOD h]
    unfold bitPoly bitP
    split
    · exact (represents_stage hp hg (by omega)).p
    simp

theorem bit_bound (e R i : ℕ) (b : Bool) :
    1 ≤ bitP e R i b ∧ bitP e R i b ≤ (stage e R i).P := by
  have h1 := stage_pos e R i
  unfold bitP; split <;> omega

theorem word_pos (e R j : ℕ) (u : Word k) : 1 ≤ wordProd (bitP e R) j k u := by
  induction k generalizing j with
  | zero => simp [wordProd]
  | succ k ih =>
    rw [wordProd]
    exact one_le_mul_of_one_le_of_one_le (bit_bound ..).1 (ih _ _)

theorem word_bound (e : ℕ) (hj : j+k ≤ R) (u : Word k) :
    (stage e R (j+k)).P * wordProd (bitP e R) j k u ≤ (stage e R j).P := by
  induction k generalizing j with
  | zero => simp [wordProd]
  | succ k ih =>
    rw [wordProd, show j + (k+1) = j+1+k by omega, mul_left_comm]
    apply le_trans _ (stage_square (by omega))
    rw [sq]
    refine mul_le_mul (bit_bound ..).2 (ih (by omega) _) ?_ ?_
    · exact (mul_pos (stage_pos ..) (word_pos ..)).le
    exact (show (0:ℤ) ≤ 1 by decide).trans (stage_pos ..)

theorem word_first (e : ℕ) (hj : j+(k+1) ≤ R) {u v : Word (k+1)}
    (hu : u 0 = false) (hv : v 0 = true) :
    (stage e R (j+(k+1))).P * wordProd (bitP e R) j (k+1) u ≤ wordProd (bitP e R) j (k+1) v := by
  rw [wordProd, wordProd, hu, hv, show j + (k+1) = j+1+k by omega]
  simp only [bitP, Bool.false_eq_true, ↓reduceIte, one_mul]
  apply le_trans (word_bound e (by omega) _)
  exact le_mul_of_one_le_right (by have := stage_pos e R (j+1); omega) (word_pos ..)

theorem word_separate (e : ℕ) (hj : j+k ≤ R) {u v : Word k} (hne : u ≠ v) :
    (stage e R (j+k)).P * wordProd (bitP e R) j k u ≤ wordProd (bitP e R) j k v ∨
    (stage e R (j+k)).P * wordProd (bitP e R) j k v ≤ wordProd (bitP e R) j k u := by
  induction k generalizing j with
  | zero => exact absurd (funext fun i => Fin.elim0 i) hne
  | succ k ih =>
    by_cases h0 : u 0 = v 0
    · have ht : (fun i : Fin k => u i.succ) ≠ fun i => v i.succ := by
        intro hh
        apply hne
        funext i
        exact Fin.cases h0 (congrFun hh) i
      have h1 : 0 ≤ bitP e R (j+1) (v 0) := le_trans (by decide) (bit_bound ..).1
      rw [wordProd, wordProd, h0, show j + (k+1) = j+1+k by omega, mul_left_comm,
        mul_left_comm (stage e R (j+1+k)).P]
      exact (ih (j := j+1) (by omega) ht).imp (mul_le_mul_of_nonneg_left · h1)
        (mul_le_mul_of_nonneg_left · h1)
    cases hu : u 0 <;> cases hv : v 0
    · exact absurd (hu.trans hv.symm) h0
    · exact .inl (word_first e hj hu hv)
    · exact .inr (word_first e hj hv hu)
    exact absurd (hu.trans hv.symm) h0

end MirrorPeriods.Index
