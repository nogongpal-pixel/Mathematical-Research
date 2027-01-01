/-
Model ID: GPT-6 (exact ID unavailable)
Boundary integrals for u·t in Hsu–Yao 1.6. The two diagonal valuations
on the tested rays are nonnegative. Off those rays the coefficient array
can be arbitrary. Only the integral of the unit bidisc is prescribed.
-/
import Bounds
import Euler
namespace BKN.Scalars
open Bounds

/-- A domain is represented on pole orders. For nonnegative m,n the
maximum norm exponents of the triangular matrices are m+x and n+y. -/
abbrev Domain := Nat → Nat → Prop

def fibre (d m n : Nat) : Domain :=
  fun x y => IntegralEntries d (m+x) (n+y)

def unitBox : Domain := fun x y => x = 0 ∧ y = 0

theorem fibre_eq (d m n : Nat) (h : 2*m+n = 2*d) (x y : Nat) :
    fibre d m n x y ↔ unitBox x y :=
  (integral_iff d (m+x) (n+y)).trans (boundary d m n x y h)

variable {R : Type} (s : Scalars R)

structure Volume where
  measure : Domain → R
  congr : ∀ U V : Domain, (∀ x y, U x y ↔ V x y) → measure U = measure V
  unit : measure unitBox = s.one

def iter (g : R → R) : Nat → R → R
  | 0, x => x
  | d+1, x => g (iter g d x)

/-- Correctness on just the nonnegative sector of the Iwasawa expansion.
k = d-m, l = 2d-n, encoded by addition to avoid truncated subtraction. -/
def expansion (v : s.Volume) (f : Series R) : Prop :=
  ∀ d m n k l, m + k = d → n + l = 2*d →
    f d k l = iter s.a d (iter s.q (m+n) (v.measure (fibre d m n)))

private theorem through (comm : ∀ x, s.q (s.a x) = s.a (s.q x)) :
    ∀ d x, s.q (iter s.a d x) = iter s.a d (s.q x)
  | 0, _ => rfl
  | n+1, x => (comm _).trans (congrArg s.a (through comm n x))

private theorem firstIter (comm : ∀ x, s.q (s.a x) = s.a (s.q x)) :
    ∀ d, s.orbit s.first d = iter s.a d (iter s.q d s.one)
  | 0 => rfl
  | n+1 => (congrArg s.first (firstIter comm n)).trans
      (congrArg s.a (s.through comm n _))

private theorem secondIter (comm : ∀ x, s.q (s.a x) = s.a (s.q x)) :
    ∀ d, s.orbit s.second d = iter s.a d (iter s.q (2*d) s.one)
  | 0 => rfl
  | n+1 => (congrArg s.second (secondIter comm n)).trans
      (congrArg s.a ((congrArg s.q (s.through comm n _)).trans
        (s.through comm n _)))

theorem face (v : s.Volume) (f : Series R) (h : s.expansion v f)
    (d m n k l : Nat) (hm : m+k = d) (hn : n+l = 2*d) (e : 2*m+n = 2*d) :
    f d k l = iter s.a d (iter s.q (m+n) s.one) :=
  (h d m n k l hm hn).trans
    (congrArg (fun x => iter s.a d (iter s.q (m+n) x))
      ((v.congr _ _ (fibre_eq d m n e)).trans v.unit))

theorem noTwist (v : s.Volume) (f : Series R)
    (comm : ∀ x, s.q (s.a x) = s.a (s.q x)) (h : s.expansion v f) :
    ¬ (s.boundedDegree (s.euler f) ∨ s.boundedDegree f) := by
  apply s.obstruction f
  exact ⟨fun d => (s.face v f h d d 0 0 (2*d) rfl (Nat.zero_add _) rfl).trans
      (s.firstIter comm d).symm,
    fun d => (s.face v f h d 0 (2*d) d 0 (Nat.zero_add _) rfl (Nat.zero_add _)).trans
      ((congrArg (fun n => iter s.a d (iter s.q n s.one)) (Nat.zero_add _)).trans
        (s.secondIter comm d).symm)⟩
end BKN.Scalars
#print axioms BKN.Scalars.noTwist
