/-
Model ID: GPT-6 (exact ID unavailable)
Polynomial clearing for coefficients extracted from an algebra of jets.
Lists are in increasing powers. Shift the Laurent series first so F(0) = 0,
then saturated predecessor represents all negative indices by index zero.
The theorem only uses the recurrence on the upper tail.
-/
namespace BKN.Jet

structure Ops (B : Type) where
  zero : B
  add : B → B → B
  mul : B → B → B
  zeroAdd : ∀ b, add zero b = b
  addZero : ∀ b, add b zero = b
  zeroMul : ∀ b, mul zero b = zero
  mulZero : ∀ b, mul b zero = zero
  mulAssoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  leftDist : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  rightDist : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  shuffle : ∀ a b c d, add (add a b) (add c d) = add (add a c) (add b d)

variable {B R : Type}
namespace Ops
variable (s : Ops B)

def coeff : List B → Nat → B
  | [], _ => s.zero
  | a::_, 0 => a
  | _::p, n+1 => coeff p n

def act : List B → (Nat → B) → Nat → B
  | [], _, _ => s.zero
  | a::p, F, n => s.add (s.mul a (F n)) (act p F n.pred)

def plus : List B → List B → List B
  | [], q => q
  | a::p, [] => a::p
  | a::p, b::q => s.add a b :: plus p q

def prod : List B → List B → List B
  | [], _ => []
  | a::p, q => s.plus (q.map (s.mul a)) (s.zero :: prod p q)

private theorem pairEq {a b c d : B} (h : a = b) (g : c = d) :
    s.add a c = s.add b d :=
  (congrArg (fun x => s.add x c) h).trans (congrArg (s.add b) g)

private theorem sumAct (F : Nat → B) : ∀ p q : List B, ∀ n,
    s.act (s.plus p q) F n = s.add (s.act p F n) (s.act q F n)
  | [], q, n => (s.zeroAdd (s.act q F n)).symm
  | a::p, [], n => (s.addZero (s.act (a::p) F n)).symm
  | a::p, b::q, n =>
    (s.pairEq (s.rightDist a b (F n)) (sumAct F p q n.pred)).trans
      (s.shuffle (s.mul a (F n)) (s.mul b (F n)) (s.act p F n.pred) (s.act q F n.pred))

private theorem scaleAct (F : Nat → B) (a : B) : ∀ q : List B, ∀ n,
    s.act (q.map (s.mul a)) F n = s.mul a (s.act q F n)
  | [], _ => (s.mulZero a).symm
  | b::q, n =>
    (s.pairEq (s.mulAssoc a b (F n)) (scaleAct F a q n.pred)).trans
      (s.leftDist a (s.mul b (F n)) (s.act q F n.pred)).symm

theorem prodAct (F : Nat → B) (q : List B) : ∀ p : List B, ∀ n,
    s.act (s.prod p q) F n = s.act p (s.act q F) n
  | [], _ => rfl
  | a::p, n =>
    (s.sumAct F (q.map (s.mul a)) (s.zero :: s.prod p q) n).trans
      (s.pairEq (s.scaleAct F a q n)
        ((s.pairEq (s.zeroMul (F n)) (prodAct F q p n.pred)).trans
          (s.zeroAdd (s.act p (s.act q F) n.pred))))

private theorem nullAct (F : Nat → B) : ∀ p : List B,
    (∀ i, s.coeff p i = s.zero) → ∀ n, s.act p F n = s.zero
  | [], _, _ => rfl
  | _::p, h, n =>
    (s.pairEq ((congrArg (fun x => s.mul x (F n)) (h 0)).trans (s.zeroMul (F n)))
      (nullAct F p (fun i => h (i+1)) n.pred)).trans (s.zeroAdd _)

theorem congrAct (F : Nat → B) : ∀ p q : List B,
    (∀ i, s.coeff p i = s.coeff q i) → ∀ n, s.act p F n = s.act q F n
  | [], q, h, n => (s.nullAct F q (fun i => (h i).symm) n).symm
  | a::p, [], h, n => s.nullAct F (a::p) h n
  | _::p, _::q, h, n =>
    s.pairEq (congrArg (fun x => s.mul x (F n)) (h 0))
      (congrAct F p q (fun i => h (i+1)) n.pred)

private theorem late (F : Nat → B) (N : Nat) (h : ∀ n, N ≤ n → F n = s.zero) :
    ∀ q : List B, ∀ n, N + q.length ≤ n → s.act q F n = s.zero
  | [], _, _ => rfl
  | _::_, 0, hn => False.elim (Nat.not_succ_le_zero _ hn)
  | a::q, n+1, hn =>
    let e := h (n+1) (Nat.le_trans (Nat.le_add_right N (a::q).length) hn)
    (s.pairEq ((congrArg (s.mul a) e).trans (s.mulZero a))
      (late F N h q n (Nat.le_of_succ_le_succ hn))).trans (s.zeroAdd _)

end Ops

/-- A scalar-linear coefficient extraction, for example extraction
of one Taylor coefficient in B = R[ε]/(ε^k). -/
structure Extraction (r : Ops R) (s : Ops B) where
  scalar : R → B
  out : B → R
  outZero : out s.zero = r.zero
  outAdd : ∀ a b, out (s.add a b) = r.add (out a) (out b)
  linear : ∀ a b, out (s.mul (scalar a) b) = r.mul a (out b)

variable {r : Ops R} {s : Ops B} (e : Extraction r s)

theorem Extraction.commute (F : Nat → B) : ∀ D : List R, ∀ n,
    e.out (s.act (D.map e.scalar) F n) = r.act D (fun i => e.out (F i)) n
  | [], _ => e.outZero
  | a::D, n =>
    (e.outAdd (s.mul (e.scalar a) (F n)) (s.act (D.map e.scalar) F n.pred)).trans
      (r.pairEq (e.linear a (F n)) (commute F D n.pred))

/-- If P clears the B-valued shell tail, and the scalar D = QP as
polynomials over B, then D clears the extracted scalar tail. -/
theorem Extraction.clear (F : Nat → B) (D : List R) (Q P : List B) (N : Nat)
    (divides : ∀ i, s.coeff (D.map e.scalar) i = s.coeff (s.prod Q P) i)
    (tail : ∀ n, N ≤ n → s.act P F n = s.zero) :
    ∀ n, N + Q.length ≤ n → r.act D (fun i => e.out (F i)) n = r.zero :=
  fun n hn =>
    let mul := (s.congrAct F _ _ divides n).trans (s.prodAct F P Q n)
    (e.commute F D n).symm.trans
      ((congrArg e.out (mul.trans (s.late _ N tail Q n hn))).trans e.outZero)
end BKN.Jet
#print axioms BKN.Jet.Extraction.clear
