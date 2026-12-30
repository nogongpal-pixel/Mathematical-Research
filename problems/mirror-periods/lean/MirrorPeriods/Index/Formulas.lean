module

public import MirrorPeriods.Index.Quotient

/-!
# Exact division and the original alternating product for m prime
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {d x : ℤ} {u : State} {e : ℕ}

theorem input_succ (h : syl e ≡ 1 [ZMOD d]) : syl (e+1) ≡ 1 [ZMOD d] := by
  simpa only [syl, next, sub_self, mul_zero, zero_add] using
    (h.mul (h.sub_right 1)).add_right 1

theorem step_one (h : Congr d u initial) (hx : x ≡ 1 [ZMOD d]) :
    Congr d (step u x) initial := by
  have hc := h.step hx
  rcases hc with ⟨a,b,c⟩
  simp [Int.ModEq, initial, reduce, step, extra] at a b c
  exact ⟨a,b,c⟩

theorem state_one (h : syl e ≡ 1 [ZMOD d]) (k : ℕ) :
    Congr d (exactState e k) initial := by
  induction k generalizing e with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    simpa only [exactState, sequence_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      using step_one (ih (input_succ h)) h

theorem row_cases (n : ℕ) : row n = odd ∨ row n = even := by
  by_cases h : n%2 = 1 <;> simp [row, h]

theorem integral (n : ℕ) :
    (row n).den * E n = (row n).mult * (exponents n).prod + 1 := by
  apply Int.mul_ediv_cancel'
  have hs : syl (row n).start ≡ 1 [ZMOD (row n).den] := by
    rcases row_cases n with h | h <;> rw [h] <;> decide
  rw [exponents, read_word, ← Int.modEq_zero_iff_dvd]
  refine ((((state_one hs (count n)).prod).mul_left (row n).mult).add_right 1).trans ?_
  rcases row_cases n with h | h <;> rw [h] <;> decide

theorem integral_b (n : ℕ) :
    (row n).den * bPrime n =
      1 + (row n).mult * (exponents n).prod +
        (row n).den * (row n).delta * B (exponents n) := by
  change (row n).den * (E n + (row n).delta * B (exponents n)) = _
  rw [mul_add, integral, mul_assoc, add_comm _ (1:ℤ)]

theorem even_length (e k : ℕ) : (-1:ℤ)^(word e k).length = 1 := by
  induction k generalizing e with
  | zero => simp [word, sequence]
  | succ k ih =>
    simpa only [word, sequence_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      even_pair] using ih (e+1)

theorem alternating_m (n : ℕ) :
    mPrime n = B ((row n).den :: bPrime n :: (exponents n).reverse) := by
  have h : (-1:ℤ)^(exponents n).length = 1 := even_length _ _
  simp only [mPrime, Row.m, bPrime, B, List.length_cons, List.length_reverse, pow_succ, h,
    readWord]
  ring

theorem initial_cases : mPrime 2 = 19 ∧ mPrime 3 = 493 ∧ mPrime 4 = 1201495 := by decide +kernel

end MirrorPeriods.Index
