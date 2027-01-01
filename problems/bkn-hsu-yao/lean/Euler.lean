/-
Hsu–Yao 1.6. The coefficient obstruction over arbitrary scalar data.
Model ID: GPT-6 (exact ID unavailable)

Index I by (d,k,l) = (d,d-m,2d-n). All are natural numbers on the
support cone. This is a change of monomials, with inverse (d,d-k,2d-l).
Here (d,0,2d) and (d,d,0) are the two tested rays.
-/
namespace BKN

abbrev Series (R : Type) := Nat → Nat → Nat → R

/-- In C, take q x = 5*x and a x = θ(5)*x. -/
structure Scalars (R : Type) where
  zero : R
  one : R
  nz : one ≠ zero
  sub : R → R → R
  subZero : ∀ x, sub x zero = x
  subEq : ∀ x y, sub x y = zero → x = y
  q : R → R
  qOne : q one ≠ one
  qZero : q zero = zero
  qInj : ∀ {x y}, q x = q y → x = y
  a : R → R
  aZero : a zero = zero
  aInj : ∀ {x y}, a x = a y → x = y

namespace Scalars
variable {R : Type} (s : Scalars R)

def back (z : R) : Nat → Nat → (Nat → R) → R
  | 0, n, f => f n
  | _+1, 0, _ => z
  | i+1, n+1, f => back z i n f

/-- Multiply by (1-X Y^(1-i) Z^(2-j)) in the original coordinates. -/
def factor (i j : Nat) (f : Series R) : Series R
  | 0, k, l => f 0 k l
  | d+1, k, l => s.sub (f (d+1) k l)
      (back s.zero i k (fun x => back s.zero j l (f d x)))

/-- Sym² ⊕ Sym⁴. The two copies of the central weight both occur. -/
def euler (f : Series R) : Series R :=
  s.factor 2 2 (s.factor 1 2 (s.factor 1 4 (s.factor 1 3
    (s.factor 1 2 (s.factor 1 1 (s.factor 1 0 (s.factor 0 2 f)))))))

def boundedDegree (f : Series R) : Prop :=
  ∃ D, ∀ d, D ≤ d → ∀ k l, f d k l = s.zero

def first (x : R) := s.a (s.q x)
def second (x : R) := s.a (s.q (s.q x))

def orbit (u : R → R) : Nat → R
  | 0 => s.one
  | n+1 => u (orbit u n)

def edges (f : Series R) : Prop :=
  (∀ d, f d 0 (2*d) = s.orbit s.first d) ∧
  (∀ d, f d d 0 = s.orbit s.second d)

theorem ray₁ (f : Series R) (d : Nat) :
    s.euler f (d+1) 0 (2*(d+1)) = s.sub (f (d+1) 0 (2*(d+1))) (f d 0 (2*d)) :=
  let strip (x : R) := s.sub x s.zero
  let drop (x : R) : strip (strip (strip (strip (strip (strip (strip x)))))) = x :=
    (s.subZero _).trans ((s.subZero _).trans ((s.subZero _).trans
    ((s.subZero _).trans ((s.subZero _).trans ((s.subZero _).trans (s.subZero _))))))
  drop (s.sub (f (d+1) 0 (2*(d+1))) (f d 0 (2*d)))

theorem base (f : Series R) (d : Nat) :
    s.factor 0 2 f d d 0 = f d d 0 :=
  match d with
  | 0 => rfl
  | _+1 => s.subZero _

theorem dropOuter (g : Series R) (d : Nat) :
    s.factor 2 2 g (d+1) (d+1) 0 = g (d+1) (d+1) 0 :=
  match d with
  | 0 => s.subZero _
  | _+1 => s.subZero _

theorem ray₂ (f : Series R) (d : Nat) :
    s.euler f (d+1) (d+1) 0 = s.sub (f (d+1) (d+1) 0) (f d d 0) :=
  let g := s.factor 0 2 f
  let strip (x : R) := s.sub x s.zero
  let drop (x : R) : strip (strip (strip (strip (strip x)))) = x :=
    (s.subZero _).trans ((s.subZero _).trans ((s.subZero _).trans
    ((s.subZero _).trans (s.subZero _))))
  (s.dropOuter (s.factor 1 2 (s.factor 1 4 (s.factor 1 3
    (s.factor 1 2 (s.factor 1 1 (s.factor 1 0 g)))))) d).trans
    ((drop (s.sub (g (d+1) (d+1) 0) (g d d 0))).trans
      ((congrArg (fun x => s.sub x (g d d 0)) (s.base f (d+1))).trans
        (congrArg (s.sub (f (d+1) (d+1) 0)) (s.base f d))))

theorem fixed {u : R → R} (inj : ∀ {x y}, u x = u y → x = y) :
    ∀ d, s.orbit u (d+1) = s.orbit u d → u s.one = s.one
  | 0, h => h
  | n+1, h => fixed inj n (inj h)

theorem nonzero : ∀ d, s.orbit s.first d ≠ s.zero
  | 0 => s.nz
  | n+1 => fun h => nonzero n (s.qInj ((s.aInj (h.trans s.aZero.symm)).trans s.qZero.symm))

theorem unramified (f : Series R) (h : s.edges f) (D : Nat)
    (e : ∀ k l, s.euler f (D+1) k l = s.zero) : False :=
  let e₁ := s.subEq _ _ ((s.ray₁ f D).symm.trans (e 0 (2*(D+1))))
  let e₂ := s.subEq _ _ ((s.ray₂ f D).symm.trans (e (D+1) 0))
  let h₁ := s.fixed (u := s.first) (fun eq => s.qInj (s.aInj eq)) D
    ((h.1 (D+1)).symm.trans (e₁.trans (h.1 D)))
  let h₂ := s.fixed (u := s.second) (fun eq => s.qInj (s.qInj (s.aInj eq))) D
    ((h.2 (D+1)).symm.trans (e₂.trans (h.2 D)))
  s.qOne (s.qInj (s.aInj (h₂.trans h₁.symm)))

theorem obstruction (f : Series R) (h : s.edges f) :
    ¬ (s.boundedDegree (s.euler f) ∨ s.boundedDegree f) :=
  fun b => b.elim
    (fun ⟨D,e⟩ => s.unramified f h D (e (D+1) (Nat.le_succ D)))
    (fun ⟨D,e⟩ => s.nonzero D ((h.1 D).symm.trans (e D (Nat.le_refl _) 0 (2*D))))

end Scalars
end BKN

#print axioms BKN.Scalars.ray₁
#print axioms BKN.Scalars.ray₂
#print axioms BKN.Scalars.obstruction
