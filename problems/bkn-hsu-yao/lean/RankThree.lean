/-
Model ID: GPT-6 (exact ID unavailable)
The rank-three residual count. Each simple label encodes twice the
nonnegative exponent. The tables use simple root digits starting at
the units digit, using the short simple first for G₂ and last for B₂.
-/
namespace BKN.RankThree
set_option maxHeartbeats 3000000
set_option maxRecDepth 2000

inductive Shape where
  | a111 | a21 | b21 | g21 | a3 | b3 | c3

inductive Label where
  | zero | half | one

open Shape Label

def roots : Shape → List Nat
  | a111 => [1,10,100]
  | a21 => [1,10,11,100]
  | b21 => [1,10,11,21,100]
  | g21 => [1,10,11,12,13,23,100]
  | a3 => [1,10,11,100,110,111]
  | b3 => [1,10,11,100,110,111,210,211,221]
  | c3 => [1,10,11,100,110,111,120,121,122]

def twice : Label → Nat
  | zero => 0
  | half => 1
  | one => 2

def value (a b c : Label) (r : Nat) : Nat :=
  (r % 10) * twice a + (r / 10 % 10) * twice b + (r / 100) * twice c

def count (s : Shape) (a b c : Label) (n : Nat) : Nat :=
  ((roots s).filter fun r => value a b c r == n).length

def exceptional : Shape → Label → Label → Label → Bool
  | g21, zero, one, one => true
  | c3, one, zero, one => true
  | _, _, _, _ => false

def principal : Label → Label → Label → Bool
  | one, one, one => true
  | _, _, _ => false

def check (s : Shape) (a b c : Label) : Bool :=
  let p := count s a b c 2
  let z := count s a b c 0
  decide (p ≤ 3 + 2*z ∧
    (p = 3 + 2*z ↔ (principal a b c = true ∧ z = 0) ∨ (exceptional s a b c = true ∧ z = 1)))

def allLabels (f : Label → Bool) := f zero && f half && f one

def allCases (s : Shape) :=
  allLabels fun a => allLabels fun b => allLabels fun c => check s a b c

theorem total : ∀ s : Shape, allCases s = true
  | a111 => rfl
  | a21 => rfl
  | b21 => rfl
  | g21 => rfl
  | a3 => rfl
  | b3 => rfl
  | c3 => rfl

theorem both : ∀ {x y : Bool}, (x && y) = true → x = true ∧ y = true
  | true, true, _ => ⟨rfl,rfl⟩
  | true, false, h => nomatch h
  | false, _, h => nomatch h

theorem each (f : Label → Bool) (h : allLabels f = true) :
    ∀ x : Label, f x = true
  | zero => (both (both h).1).1
  | half => (both (both h).1).2
  | one => (both h).2

theorem classify (s : Shape) (a b c : Label) : check s a b c = true :=
  each (check s a b)
    (each (fun y => allLabels (check s a y))
      (each (fun x => allLabels fun y => allLabels (check s x y)) (total s) a) b) c

theorem residual (s : Shape) (a b c : Label)
    (h : count s a b c 2 = 3 + 2 * count s a b c 0) :
    (principal a b c = true ∧ count s a b c 0 = 0) ∨
    (exceptional s a b c = true ∧ count s a b c 0 = 1) :=
  let key : count s a b c 2 ≤ 3 + 2 * count s a b c 0 ∧
    (count s a b c 2 = 3 + 2 * count s a b c 0 ↔
      (principal a b c = true ∧ count s a b c 0 = 0) ∨
      (exceptional s a b c = true ∧ count s a b c 0 = 1)) :=
    of_decide_eq_true (classify s a b c)
  key.2.mp h

end BKN.RankThree
#print axioms BKN.RankThree.classify
#print axioms BKN.RankThree.residual
