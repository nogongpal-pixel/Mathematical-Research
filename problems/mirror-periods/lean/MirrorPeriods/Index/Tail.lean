module

public import MirrorPeriods.Index.Character

/-!
# Alternating sums of terminal subwords in the final loop exponent
-/

@[expose] public section
namespace MirrorPeriods.Index

/-- Sum of B over successive terminal subwords, with alternating signs. -/
def T : List ℤ → ℤ
  | [] => 1
  | b :: a => B (b :: a) - T a

def w (x : ℤ) (a : List ℤ) := (x-1)*T a-1

theorem B_single (a : List ℤ) (x : ℤ) :
    B (a ++ [x]) = a.prod*x - B a := by
  induction a with
  | nil => simp [B]
  | cons y a ih =>
    simp only [List.cons_append, B, ih, List.prod_cons, List.length_append, pow_add,
      List.length_cons, List.length_nil]
    ring

theorem T_append (a : List ℤ) (y x : ℤ) :
    T (a ++ [y,x]) = T a + y*(x-1)*B a.reverse + (-1:ℤ)^a.length*(1-(x-1)) := by
  induction a with
  | nil => simp [T, B]; ring
  | cons z a ih =>
    rw [List.cons_append, T, ih, T.eq_2, ← List.cons_append, B_append,
      List.prod_cons, List.reverse_cons, B_single, List.prod_reverse, List.length_cons, pow_succ]
    ring

theorem w_pair {a : List ℤ} (ha : (-1:ℤ)^a.length = 1) (x : ℤ) :
    x*w x (pair a x) = (x-1)^2*(readWord (pair a x)).g + w (next x) a := by
  rw [read_pair ha]
  simp only [w, pair, T_append, ha, step, readWord, next]
  ring

theorem word_succ (e k : ℕ) : word e (k+1) = pair (word (e+1) k) (syl e) := by
  simp only [word, sequence_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem product_w (e k : ℕ) :
    (syl e-1)*(exactState e k).g*(exactState e k).t-1 =
      (exactState e k).P*w (syl e) (word e k) := by
  induction k generalizing e with
  | zero => simp [word, exactState, sequence, initial, w, T]
  | succ k ih =>
    have ht := w_pair (even_length (e+1) k) (syl e)
    rw [read_pair (even_length _ _), read_word] at ht
    apply mul_left_cancel₀ (show syl e ≠ 0 by have := syl_ge e; omega)
    rw [exact_succ, word_succ, transfer (x := syl e) (ih (e+1)), mul_left_comm (syl e)
      (step _ _).P, ht, syl]

end MirrorPeriods.Index
