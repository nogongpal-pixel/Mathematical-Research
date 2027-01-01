/-
Model ID: GPT-6 (exact ID unavailable)
A completely specified coefficient array for the Iwasawa test.
No expansion, volume, convergence or edge hypotheses in the final theorem.
-/
import Shells
namespace BKN.Scalars
open Bounds

variable {R : Type} (s : Scalars R)

/-- Weight at pole order r. For r>0 the shell has volume q^r-q^(r-1).
The box at r=0 has volume one. -/
def weight : Nat → R → R
  | 0, x => x
  | r+1, x => s.sub (iter s.q (r+1) x) (iter s.q r x)

structure Addition where
  plus : R → R → R
  plusZero : ∀ x, plus x s.zero = x

def sum (p : s.Addition) (g : Nat → R) : Nat → R
  | 0 => g 0
  | n+1 => p.plus (sum p g n) (s.weight (n+1) (g (n+1)))

def volume (p : s.Addition) (d m n : Nat) : R :=
  s.sum p (fun x => s.sum p (fun y =>
    if 2*(m+x)+(n+y) ≤ 2*d then s.one else s.zero) (2*d)) d

/-- |d-k| from the unsigned defect index. -/
def distance : Nat → Nat → Nat
  | 0, k => k
  | d+1, 0 => d+1
  | d+1, k+1 => distance d k

def integral (p : s.Addition) : Series R :=
  fun d k l =>
    let m := distance d k
    let n := distance (2*d) l
    iter s.a d (iter s.q (m+n) (s.volume p d m n))

theorem symmetric : ∀ m k, distance (m+k) k = m
  | m, 0 => match m with
    | 0 => rfl
    | _+1 => rfl
  | m, k+1 => symmetric m k

private theorem iterZero : ∀ n, iter s.q n s.zero = s.zero
  | 0 => rfl
  | n+1 => (congrArg s.q (iterZero n)).trans s.qZero

private theorem emptyShell (n : Nat) : s.weight (n+1) s.zero = s.zero :=
  (congrArg (fun x => s.sub x (iter s.q n s.zero)) (s.iterZero (n+1))).trans
    ((congrArg (s.sub s.zero) (s.iterZero n)).trans (s.subZero _))

theorem unitOnly (p : s.Addition) (g : Nat → R)
    (h : ∀ n, g (n+1) = s.zero) : ∀ n, s.sum p g n = g 0
  | 0 => rfl
  | n+1 =>
    let empty := (congrArg (s.weight (n+1)) (h n)).trans (s.emptyShell n)
    (congrArg (p.plus (s.sum p g n)) empty).trans
      ((p.plusZero _).trans (unitOnly p g h n))

private theorem succNonzero (n : Nat) (h : n+1 = 0) : False :=
  Nat.not_succ_le_zero n (Nat.le_of_eq h)

theorem unitVolume (p : s.Addition) (d m n : Nat) (e : 2*m+n = 2*d) :
    s.volume p d m n = s.one :=
  let g := fun x y => if 2*(m+x)+(n+y) ≤ 2*d then s.one else s.zero
  let inner := fun x => s.sum p (g x) (2*d)
  let row (x : Nat) : inner x = g x 0 :=
    s.unitOnly p (g x) (fun y => if_neg (fun h =>
      succNonzero y ((boundary d m n x (y+1) e).mp h).2)) (2*d)
  let vanish (x : Nat) : inner (x+1) = s.zero :=
    (row (x+1)).trans (if_neg (fun h =>
      succNonzero x ((boundary d m n (x+1) 0 e).mp h).1))
  (s.unitOnly p inner vanish d).trans ((row 0).trans (if_pos (Nat.le_of_eq e)))

theorem faceCount (p : s.Addition) (d m n k l : Nat)
    (hm : m+k = d) (hn : n+l = 2*d) (e : 2*m+n = 2*d) :
    s.integral p d k l = iter s.a d (iter s.q (m+n) s.one) :=
  let row := fun i j => iter s.a d (iter s.q (i+j) (s.volume p d i j))
  let u : distance d k = m := (congrArg (fun a => distance a k) hm.symm).trans (symmetric m k)
  let v : distance (2*d) l = n := (congrArg (fun a => distance a l) hn.symm).trans (symmetric n l)
  (congrArg (fun i => row i (distance (2*d) l)) u).trans
    ((congrArg (row m) v).trans
      (congrArg (fun x => iter s.a d (iter s.q (m+n) x)) (s.unitVolume p d m n e)))

theorem twoRays (p : s.Addition) (comm : ∀ x, s.q (s.a x) = s.a (s.q x)) :
    ¬ (s.boundedDegree (s.euler (s.integral p)) ∨ s.boundedDegree (s.integral p)) := by
  apply s.obstruction
  exact ⟨fun d => (s.faceCount p d d 0 0 (2*d) rfl (Nat.zero_add _) rfl).trans
      (s.firstIter comm d).symm,
    fun d => (s.faceCount p d 0 (2*d) d 0 (Nat.zero_add _) rfl (Nat.zero_add _)).trans
      ((congrArg (fun n => iter s.a d (iter s.q n s.one)) (Nat.zero_add _)).trans
        (s.secondIter comm d).symm)⟩

end BKN.Scalars
#print axioms BKN.Scalars.twoRays
