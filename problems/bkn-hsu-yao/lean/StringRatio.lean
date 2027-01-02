/-
Model ID: GPT-6 (exact ID unavailable)
From the diagonal Frobenius multiset to the reduced gamma numerator.
All computations concern formal coefficients at the grading origin.
-/
import Multiplicities

namespace BKN.LocalFactors
variable {A R : Type} {s : Anchored.Ops A} {d : LinearFactor s R}

namespace Euler
variable (g : Euler d)

theorem chain : ∀ (l r : List R) u n, d.multiply (l++r) u n =
    d.multiply r (d.multiply l u) n
  | [], _, _, _ => rfl
  | a::l, r, u, n => chain l r (d.pad a u) n

theorem preserve : ∀ (l : List R) u v, (∀ i, u i = v i) →
    ∀ i, d.multiply l u i = d.multiply l v i
  | [], _, _, e, i => e i
  | a::l, u, v, e, i =>
    preserve l (d.pad a u) (d.pad a v) (fun j => match j with
      | 0 => e 0
      | n+1 => (congrArg (fun x => d.diff a x (u n)) (e (n+1))).trans
          (congrArg (d.diff a _) (e n))) i

include g

theorem inject : ∀ l u v, (∀ i, d.multiply l u i = d.multiply l v i) →
    ∀ i, u i = v i
  | [], _, _, e, i => e i
  | a::l, u, v, e, i => g.unique a u v (inject l (d.pad a u) (d.pad a v) e) i


theorem commute : ∀ (l r : List R) u i,
    d.multiply l (d.multiply r u) i = d.multiply r (d.multiply l u) i
  | [], _, _, _ => rfl
  | a::l, r, u, i => (preserve (d := d) l _ _ (g.move a r u (d.pad a u)
      (fun _ => rfl)) i).trans (commute l r (d.pad a u) i)

/-- Collect all interior factors after the two endpoints. -/
theorem collect (a : R) (m l r : List R) (u : Nat → A) (i : Nat) :
    d.multiply ((a::m) ++ (l ++ r)) u i = d.multiply ((a::l) ++ (m ++ r)) u i :=
  (chain (d := d) m (l ++ r) (d.pad a u) i).trans
    ((chain (d := d) l r _ i).trans
      ((preserve (d := d) r _ _ (g.commute l m (d.pad a u)) i).trans
        ((chain (d := d) m r _ i).symm.trans
          (chain (d := d) l (m ++ r) (d.pad a u) i).symm)))

end Euler

structure StringBlock (R : Type) where
  a : R
  n : Nat

/-- q a means the parameter q times a, not the point a⁻¹.
In the complex application gain minus loss is the floor of twice log base q
of the norm. Only the translation identity is used. -/
structure Scale (R : Type) where
  q : R → R
  gain : R → Nat
  loss : R → Nat
  growth : ∀ a, gain (q a) + loss a = gain a + 2 + loss (q a)

namespace Scale
variable (w : Scale R)

def advance (a : R) : Nat → R
  | 0 => a
  | n+1 => w.q (advance a n)

def run (a : R) : Nat → List R
  | 0 => []
  | n+1 => run a n ++ [w.advance a n]

def start (b : StringBlock R) := b.a
def stop (b : StringBlock R) := w.advance b.a (b.n+1)
def middle (b : StringBlock R) := w.run (w.q b.a) b.n
def Unitary (b : StringBlock R) := w.gain b.a + b.n = w.loss b.a

def base : List (StringBlock R) → List R
  | [] => []
  | b::l => (b.a :: w.middle b) ++ base l

def raised : List (StringBlock R) → List R
  | [] => []
  | b::l => (w.middle b ++ [w.stop b]) ++ raised l

def den (B : List (StringBlock R)) := B.map start
def num (B : List (StringBlock R)) := B.map w.stop

theorem step (a : R) : ∀ n, w.q (w.advance a n) = w.advance (w.q a) n
  | 0 => rfl
  | n+1 => congrArg w.q (step a n)

private theorem mapAppend (f : R → R) : ∀ l r : List R, (l ++ r).map f = l.map f ++ r.map f
  | [], _ => rfl
  | x::l, r => congrArg (List.cons (f x)) (mapAppend f l r)

theorem runQ (a : R) : ∀ n, (w.run a n).map w.q = w.run (w.q a) n
  | 0 => rfl
  | n+1 =>
    (mapAppend w.q (w.run a n) [w.advance a n]).trans
      ((congrArg (fun x => x ++ [w.q (w.advance a n)]) (runQ a n)).trans
        (congrArg (fun x => w.run (w.q a) n ++ [x]) (w.step a n)))


theorem diag : ∀ l, (w.base l).map w.q = w.raised l
  | [] => rfl
  | b::l =>
    let t : (b.a :: w.middle b).map w.q = w.middle b ++ [w.stop b] :=
      let r : ∀ n, (b.a :: w.run (w.q b.a) n) = w.run b.a (n+1) :=
        fun n => Nat.rec (motive := fun n => (b.a :: w.run (w.q b.a) n) = w.run b.a (n+1))
          rfl (fun j ih => (congrArg (fun x => (b.a :: w.run (w.q b.a) j) ++ [x])
            (w.step b.a j).symm).trans
              (congrArg (fun x => x ++ [w.advance b.a (j+1)]) ih)) n
      (congrArg (List.map w.q) (r b.n)).trans
        ((w.runQ b.a (b.n+1)).trans
          (congrArg (fun x => w.middle b ++ [x]) (w.step b.a b.n).symm))
    (mapAppend w.q (b.a :: w.middle b) (w.base l)).trans
      ((congrArg (fun x => x ++ (w.base l).map w.q) t).trans
        (congrArg (fun x => (w.middle b ++ [w.stop b]) ++ x) (diag l)))

theorem improves (a : R) (n : Nat) (e : w.loss a ≤ w.gain a + (n+1)) :
    w.loss (w.q a) < w.gain (w.q a) + n :=
  Nat.lt_of_add_lt_add_right
    (calc
      w.loss (w.q a) + w.loss a = w.loss a + w.loss (w.q a) := Nat.add_comm _ _
      _ < w.gain a + (n+1) + 1 + w.loss (w.q a) :=
        Nat.add_lt_add_right (Nat.lt_succ_of_le e) _
      _ = w.gain a + 2 + n + w.loss (w.q a) :=
        congrArg (· + w.loss (w.q a)) ((Nat.add_assoc (w.gain a) n 2).symm.trans
          (Nat.add_right_comm _ _ _))
      _ = w.gain a + 2 + w.loss (w.q a) + n := Nat.add_right_comm _ _ _
      _ = w.gain (w.q a) + w.loss a + n := congrArg (· + n) (w.growth a).symm
      _ = w.gain (w.q a) + n + w.loss a := Nat.add_right_comm _ _ _)

theorem beyond : ∀ n a, w.loss a ≤ w.gain a + (n+1) →
    w.loss (w.advance a (n+1)) < w.gain (w.advance a (n+1))
  | 0, a, e => w.improves a 0 e
  | n+1, a, e =>
    let r := beyond n (w.q a) (Nat.le_of_lt (w.improves a (n+1) e))
    Eq.mp (congrArg (fun x => w.loss x < w.gain x) (w.step a (n+1)).symm) r

theorem small : ∀ l, (∀ c, c ∈ l → w.Unitary c) → ∀ x, x ∈ den l → w.gain x ≤ w.loss x
  | [], _, _, h => nomatch h
  | c::l, e, _, .head _ => Nat.le_trans (Nat.le_add_right (w.gain c.a) c.n)
      (Nat.le_of_eq (e c (.head _)))
  | _::l, e, x, .tail _ h => small l (fun b hb => e b (.tail _ hb)) x h

theorem big : ∀ l, (∀ c, c ∈ l → w.Unitary c) → ∀ x, x ∈ w.num l → w.loss x < w.gain x
  | [], _, _, h => nomatch h
  | c::_, e, _, .head _ => w.beyond c.n c.a (Nat.le.step (Nat.le_of_eq (e c (.head _)).symm))
  | _::l, e, x, .tail _ h => big l (fun b hb => e b (.tail _ hb)) x h

theorem disjoint (l) (h : ∀ c, c ∈ l → w.Unitary c) :
    ∀ x, x ∈ den l → ∀ y, y ∈ w.num l → y ≠ x :=
  fun x hx y hy e => Nat.not_lt_of_le (w.small l h x hx)
    (Eq.mp (congrArg (fun z => w.loss z < w.gain z) e) (w.big l h y hy))

variable (g : Euler d)
include g
theorem reduce : ∀ l u v,
    (∀ i, d.multiply (w.base l) u i = d.multiply (w.raised l) v i) →
    ∀ i, d.multiply (den l) u i = d.multiply (w.num l) v i
  | [], _, _, h, _ => h _
  | b::l, u, v, h, i =>
    let m := w.middle b
    let x := d.pad b.a u
    let y := d.pad (w.stop b) v
    let left : ∀ j, d.multiply m (d.multiply (w.base l) x) j =
        d.multiply (w.base (b::l)) u j :=
      fun j => (g.commute m (w.base l) x j).trans
        (Euler.chain (d := d) m (w.base l) x j).symm
    let right : ∀ j, d.multiply (w.raised (b::l)) v j =
        d.multiply m (d.multiply (w.raised l) y) j :=
      fun j => (Euler.chain (d := d) (m ++ [w.stop b]) (w.raised l) v j).trans
        ((Euler.preserve (d := d) (w.raised l) _ _ (fun k =>
          (Euler.chain (d := d) m [w.stop b] v k).trans
            (g.move (w.stop b) m v y (fun _ => rfl) k)) j).trans
          (g.commute (w.raised l) m y j))
    reduce l x y (g.inject m _ _ (fun j => (left j).trans ((h j).trans (right j)))) i

theorem fullPoles [DecidableEq R] (l) (unit : ∀ c, c ∈ l → w.Unitary c)
    (u : Nat → A)
    (h : ∀ i, d.multiply (w.base l) u i = d.multiply ((w.base l).map w.q) g.delta i)
    (k) (endK : s.Ends (d.factors k u)) : ∀ x, count x (den l) ≤ count x k :=
  let h' := w.reduce g l u g.delta (fun i => (h i).trans
    (congrArg (fun x => d.multiply x g.delta i) (w.diag l)))
  g.divides (den l) (w.num l) k u h' (w.disjoint l unit) endK

end Scale
end BKN.LocalFactors
#print axioms BKN.LocalFactors.Scale.disjoint
#print axioms BKN.LocalFactors.Scale.reduce
#print axioms BKN.LocalFactors.Scale.fullPoles
