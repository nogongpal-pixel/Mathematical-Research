module

public import MirrorPeriods.Index.Machine
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.Ring

/-!
# Alternating prefix products and the two directions around the loop
-/

@[expose] public section
namespace MirrorPeriods.Index

/-- The alternating prefix product B of Esser–Totaro, section 3.
In particular B [] = 1 and B [x,y] = xy - x + 1. -/
def B : List ℤ → ℤ
  | [] => 1
  | a::l => a * B l - (-1:ℤ)^l.length

def pair (a : List ℤ) (x : ℤ) : List ℤ := a ++ [extra (B a) x, x]

/-- At dimension 2r+1 take e = 1 and k = r.
At dimension 2r take e = 2 and k = r-1. -/
def word (e k : ℕ) : List ℤ := (sequence e k).foldl pair []

def readWord (a : List ℤ) : State := ⟨a.prod, B a, B a.reverse⟩

theorem B_append (a : List ℤ) (x y : ℤ) :
    B (a ++ [y,x]) = B a + a.prod*y*(x-1) := by
  induction a with
  | nil => simp [B, add_comm]
  | cons z a ih =>
    simp only [List.cons_append, B, ih, List.prod_cons, List.length_append, pow_add,
      List.length_cons, List.length_nil]
    ring

theorem even_pair (a : List ℤ) (x : ℤ) :
    (-1:ℤ)^(pair a x).length = (-1:ℤ)^a.length := by simp [pair, pow_add]

theorem read_pair {a : List ℤ} (ha : (-1:ℤ)^a.length = 1) (x : ℤ) :
    readWord (pair a x) = step (readWord a) x := by
  simp only [readWord, pair, step, B_append, List.prod_append, List.prod_cons,
    List.prod_nil, mul_one, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, B, List.length_cons, List.length_reverse, pow_succ, ha]
  congr 1
  all_goals ring

theorem read_fold {a : List ℤ} (ha : (-1:ℤ)^a.length = 1) (l : List ℤ) :
    readWord (l.foldl pair a) = l.foldl step (readWord a) := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldl_cons, ih ((even_pair a x).trans ha), read_pair ha, List.foldl_cons]

theorem read_word (e k : ℕ) : readWord (word e k) = exactState e k := by
  exact read_fold (a := []) (by simp) _

end MirrorPeriods.Index
