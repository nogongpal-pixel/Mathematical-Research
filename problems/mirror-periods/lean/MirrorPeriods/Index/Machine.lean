module

public import Mathlib.Data.Int.ModEq

/-!
# A modular evaluator for the exponents of Esser and Totaro
-/

@[expose] public section
namespace MirrorPeriods.Index

structure State where
  P : ℤ
  t : ℤ
  g : ℤ
  deriving DecidableEq

def initial : State := ⟨1, 1, 1⟩

def next (x : ℤ) := x*(x-1)+1

def syl : ℕ → ℤ
  | 0 => 2
  | n+1 => next (syl n)

def extra (t x : ℤ) := 1 + (x-1)^2*t

def step (v : State) (x : ℤ) : State :=
  let y := extra v.t x
  ⟨v.P*x*y, v.t + v.P*y*(x-1), x*y*v.g - (x-1)⟩

def reduce (d : ℤ) (v : State) : State :=
  ⟨v.P%d, v.t%d, v.g%d⟩

def inputs (d : ℤ) : ℕ → ℤ → List ℤ → List ℤ
  | 0, _, acc => acc
  | k+1, x, acc => inputs d k (next x % d) (x::acc)

def machine (d : ℤ) (e k : ℕ) :=
  (inputs d k (syl e % d) []).foldl (fun v x => reduce d (step v x)) initial

variable {d x z : ℤ} {u v : State}

structure Congr (d : ℤ) (u v : State) : Prop where
  prod : u.P ≡ v.P [ZMOD d]
  front : u.t ≡ v.t [ZMOD d]
  back : u.g ≡ v.g [ZMOD d]

def sequence (e k : ℕ) : List ℤ :=
  ((List.range' e k).map syl).reverse

def exactState (e k : ℕ) : State := (sequence e k).foldl step initial

theorem sequence_succ (e k : ℕ) :
    sequence e (k+1) = sequence (e+1) k ++ [syl e] := by
  simp only [sequence, List.range'_succ, List.map_cons, List.reverse_cons]

theorem inputs_eq (d : ℤ) (e k : ℕ) (l : List ℤ) :
    inputs d k (syl e % d) l = ((sequence e k).map (· % d)) ++ l := by
  induction k generalizing e l with
  | zero => simp [inputs, sequence]
  | succ k ih =>
    have he : next (syl e % d) % d = syl (e+1) % d :=
      let h := Int.mod_modEq (syl e) d
      (h.mul (h.sub_right 1)).add_right 1
    simp only [inputs, he, ih, sequence_succ, List.map_append, List.map_singleton,
      List.append_assoc, List.singleton_append]

theorem Congr.step (h : Congr d u v) (hx : x ≡ z [ZMOD d]) :
    Congr d (Index.step u x) (reduce d (Index.step v z)) := by
  have hy : extra u.t x ≡ extra v.t z [ZMOD d] :=
    (((hx.sub_right 1).pow 2).mul h.front).add_left 1
  exact ⟨((h.prod.mul hx).mul hy).trans (Int.mod_modEq _ _).symm,
    (h.front.add ((h.prod.mul hy).mul (hx.sub_right 1))).trans (Int.mod_modEq _ _).symm,
    (((hx.mul hy).mul h.back).sub (hx.sub_right 1)).trans (Int.mod_modEq _ _).symm⟩

theorem Congr.fold (h : Congr d u v) (l : List ℤ) :
    Congr d (l.foldl Index.step u)
      ((l.map (· % d)).foldl (fun s a => reduce d (Index.step s a)) v) := by
  induction l generalizing u v with
  | nil => exact h
  | cons a l ih =>
    exact ih (h.step (Int.mod_modEq a d).symm)

theorem machine_correct (d : ℤ) (e k : ℕ) :
    Congr d (exactState e k) (machine d e k) := by
  rw [machine, inputs_eq, List.append_nil]
  exact Congr.fold (u := initial) ⟨rfl, rfl, rfl⟩ _

end MirrorPeriods.Index
