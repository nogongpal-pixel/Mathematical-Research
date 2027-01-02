/-
Model ID: GPT-6 (exact ID unavailable)
Direct transfer of a series on a finite filtration. Shift the series so
its coefficients through degree zero vanish. P is the polynomial of the
limiting kernel. D is the polynomial of the kernel at a test point.
An observation records the coefficients AFTER multiplication by D.
-/
import Jet
import Strata
namespace BKN.KernelGraph
open BKN.Strata

variable {A B : Type}

/-- On a graph fiber one has D = QP. A polynomial numerator may already
be included in the series f. The map out absorbs fixed cohomology
classes, pushforwards and matrix entry extraction. -/
inductive Fiber (z : A) (add : A → A → A) : (Nat → A) → Prop where
  | empty (u) : (∀ n, u n = z) → Fiber z add u
  | sum {u v} : Fiber z add u → Fiber z add v →
      Fiber z add (fun n => add (u n) (v n))
  | term {R : Type} (s : Jet.Ops R) (f : Nat → R) (D Q P : List R)
      (out : R → A) : out s.zero = z →
      (∀ i, s.coeff D i = s.coeff (s.prod Q P) i) →
      Finite s.zero (s.act P f) →
      Fiber z add (fun n => out (s.act D f n))

private theorem join {z : A} (op : A → A → A) (zz : op z z = z)
    {u v : Nat → A} (h : Finite z u) (k : Finite z v) :
    Finite z (fun n => op (u n) (v n)) :=
  let ⟨M,hM⟩ := h
  let ⟨N,hN⟩ := k
  ⟨M+N, fun n hn =>
    let a := hM n (Nat.le_trans (Nat.le_add_right M N) hn)
    let b := hN n (Nat.le_trans (Nat.le_add_left N M) hn)
    (congrArg (fun x => op x (v n)) a).trans ((congrArg (op z) b).trans zz)⟩

theorem Fiber.finite {z : A} {add : A → A → A} (zz : add z z = z)
    {u} (h : Fiber z add u) : Finite z u := by
  induction h with
  | empty u g => exact ⟨0,fun n _ => g n⟩
  | sum _ _ h k => exact join add zz h k
  | term s f D Q P out hz hd h =>
    let ⟨N,hN⟩ := h
    exact ⟨N+Q.length,fun n hn =>
      let eq := (s.congrAct f D _ hd n).trans (s.prodAct f P Q n)
      (congrArg out (eq.trans (s.late _ N hN Q n hn))).trans hz⟩

/-- The input observations can be whole families of matrices in a common
coefficient space A. The output can be one matrix in another space B.
At stage k+1 the numerator on the open orbit k is a sequence in V k.
S k contains full formal series supported on the first k orbits. -/
structure Tower (A B : Type) where
  S : Nat → Type
  V : Nat → Type
  X : Nat → Type
  zero : ∀ i, V i
  z : A
  w : B
  add : A → A → A
  sum : B → B → B
  sub : A → A → A
  az : add z z = z
  sw : sum w w = w
  sz : sub z z = z
  test : ∀ k, S k → Nat → Nat → A
  target : ∀ k, S k → Nat → B
  numerator : ∀ k, S (k+1) → Nat → V k
  eval : ∀ k, V k → A
  detect : ∀ k v, eval k v = z → v = zero k
  openTest : ∀ k p n, eval k (numerator k p n) = test (k+1) p k n
  restrict : ∀ k, X k → V k
  lift : ∀ k v, ∃ x, restrict k x = v
  corr : ∀ k, List (X k) → S (k+1)
  fiber : ∀ k i, i < k → ∀ x, Fiber z add (test (k+1) (corr k x) i)
  induced : ∀ k x, Fiber w sum (target (k+1) (corr k x))
  bottom : ∀ p n, target 0 p n = w

def readAt (z : A) (f : B → A) : List B → Nat → A
  | [], _ => z
  | b::_, 0 => f b
  | _::l, n+1 => readAt z f l n

/-- Only finitely many lifts are needed. No choice over a sequence. -/
theorem liftList (z : A) (f : B → A) (hf : ∀ a, ∃ b, f b = a) :
    ∀ N (u : Nat → A), (∀ n, N ≤ n → u n = z) →
      ∃ l, ∀ n, readAt z f l n = u n
  | 0, _, h => ⟨[], fun n => (h n (Nat.zero_le _)).symm⟩
  | N+1, u, h =>
    let ⟨b,hb⟩ := hf (u 0)
    let ⟨l,hl⟩ := liftList z f hf N (fun i => u (i+1))
      (fun i hi => h (i+1) (Nat.succ_le_succ hi))
    ⟨b::l, fun | 0 => hb | i+1 => hl i⟩

namespace Tower
variable (d : Tower A B)

/-- Subtracting a graph correction with the same open numerator gives
a series supported on the closed complement. Tests are additive on
this difference. No injectivity of the closed push map is needed. -/
def Exact : Prop :=
  ∀ k p x, (∀ n, readAt (d.zero k) (d.restrict k) x n = d.numerator k p n) →
    ∃ y : d.S k, (∀ i, i < k → ∀ n, d.test k y i n =
      d.sub (d.test (k+1) p i n) (d.test (k+1) (d.corr k x) i n)) ∧
      (∀ n, d.target (k+1) p n =
        d.sum (d.target (k+1) (d.corr k x) n) (d.target k y n))

def Pass (k : Nat) (p : d.S k) := ∀ i, i < k → Finite d.z (d.test k p i)

theorem transfer (ex : d.Exact) :
    ∀ k (p : d.S k), d.Pass k p → Finite d.w (d.target k p)
  | 0, p, _ => ⟨0,fun n _ => d.bottom p n⟩
  | k+1, p, h =>
    let ⟨N,hN⟩ := h k (Nat.lt_succ_self k)
    let ⟨x,hx⟩ := liftList _ _ (d.lift k) N (d.numerator k p)
      (fun n hn => d.detect k _ ((d.openTest k p n).trans (hN n hn)))
    let ⟨y,ht,hy⟩ := ex k p x hx
    let lower : d.Pass k y := fun i hi =>
      let g := h i (Nat.lt_trans hi (Nat.lt_succ_self k))
      let q := (d.fiber k i hi x).finite d.az
      let ⟨M,hM⟩ := join d.sub d.sz g q
      ⟨M,fun n hn => (ht i hi n).trans (hM n hn)⟩
    let ⟨L,hL⟩ := join d.sum d.sw ((d.induced k x).finite d.sw)
      (transfer ex k y lower)
    ⟨L,fun n hn => (hy n).trans (hL n hn)⟩

end Tower
end BKN.KernelGraph

#print axioms BKN.KernelGraph.Fiber.finite
#print axioms BKN.KernelGraph.liftList
#print axioms BKN.KernelGraph.Tower.transfer
