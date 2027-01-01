/-
Model ID: GPT-6 (exact ID unavailable)
Finite closed-support induction with non-injective pushforwards.
Coefficient sequences start at degree zero after a Laurent shift.
-/
namespace BKN.Strata

def Finite {A : Type} (z : A) (u : Nat → A) : Prop :=
  ∃ N, ∀ n, N ≤ n → u n = z

/-- P k holds polynomial numerators on the first k strata.
V i is the coefficient group of the top open stratum at stage i+1.
E i holds its tested coefficients. X i holds polynomial graph classes.
Graph includes multiplication by the graph factor and pushforward.
Division by the orbit factor need not preserve finite support.
-/
structure Data where
  P : Nat → Type
  V : Nat → Type
  E : Nat → Type
  X : Nat → Type
  zero : ∀ i, V i
  null : ∀ i, E i
  sub : ∀ i, E i → E i → E i
  cancel : ∀ i, sub i (null i) (null i) = null i
  sum : ∀ k, P k → P k → P k
  diff : ∀ k, P k → P k → P k
  recover : ∀ k p q, sum k q (diff k p q) = p
  push : ∀ i, P i → P (i+1)
  res : ∀ i, P (i+1) → Nat → V i
  exactness : ∀ i p q, (∀ n, res i p n = res i q n) →
    ∃ y, push i y = diff (i+1) p q
  mul : ∀ i, (Nat → V i) → Nat → V i
  divide : ∀ i, (Nat → V i) → Nat → V i
  inverse : ∀ i u n, mul i (divide i u) n = u n
  graph : ∀ i, X i → P (i+1)
  liftOpen : ∀ i u, Finite (zero i) u →
    ∃ x, ∀ n, res i (graph i x) n = mul i u n
  test : ∀ k i, P k → Nat → E i
  evaluate : ∀ i, V i → E i
  detectZero : ∀ i v, evaluate i v = null i → v = zero i
  top : ∀ i p n, evaluate i (divide i (res i p) n) = test (i+1) i p n
  lower : ∀ k i, i < k → ∀ p n, test (k+1) i (push k p) n = test k i p n
  linear : ∀ k i p q n,
    test k i (diff k p q) n = sub i (test k i p n) (test k i q n)
  boundary : ∀ k i, i < k → ∀ x, Finite (null i) (test (k+1) i (graph k x))

namespace Data
variable (d : Data)

/-- Successive sums of pushed graph terms, starting on the empty support.
In the geometric application P 0 is the zero group. -/
inductive Built : (k : Nat) → d.P k → Prop where
  | start (p : d.P 0) : Built 0 p
  | step (k : Nat) (x : d.X k) (p : d.P k) : Built k p →
    Built (k+1) (d.sum (k+1) (d.graph k x) (d.push k p))

def Pass (k : Nat) (p : d.P k) := ∀ i, i < k → Finite (d.null i) (d.test k i p)

theorem topFinite (k : Nat) (p : d.P (k+1)) (h : d.Pass (k+1) p) :
    Finite (d.zero k) (d.divide k (d.res k p)) :=
  let ⟨N,hN⟩ := h k (Nat.lt_succ_self k)
  ⟨N,fun n hn => d.detectZero k _ ((d.top k p n).trans (hN n hn))⟩

theorem passesBelow (k : Nat) (p : d.P (k+1)) (x : d.X k) (y : d.P k)
    (h : d.Pass (k+1) p) (hy : d.push k y = d.diff (k+1) p (d.graph k x)) :
    d.Pass k y :=
  fun i hi =>
    let ⟨M,hM⟩ := h i (Nat.lt_trans hi (Nat.lt_succ_self k))
    let ⟨N,hN⟩ := d.boundary k i hi x
    ⟨M+N,fun n hn =>
      let a := hM n (Nat.le_trans (Nat.le_add_right M N) hn)
      let b := hN n (Nat.le_trans (Nat.le_add_left N M) hn)
      calc
        _ = d.test (k+1) i (d.push k y) n := (d.lower k i hi y n).symm
        _ = d.test (k+1) i (d.diff (k+1) p (d.graph k x)) n :=
          congrArg (fun z => d.test (k+1) i z n) hy
        _ = _ := d.linear _ _ _ _ _
        _ = _ := (congrArg (fun t => d.sub i t _) a).trans (congrArg (d.sub i _) b)
        _ = _ := d.cancel i⟩

theorem assemble : ∀ k (p : d.P k), d.Pass k p → d.Built k p
  | 0, p, _ => .start p
  | k+1, p, h =>
    let ⟨x,hx⟩ := d.liftOpen k _ (d.topFinite k p h)
    let ⟨y,hy⟩ := d.exactness k p (d.graph k x)
      (fun n => ((hx n).trans (d.inverse k _ n)).symm)
    let eq := (congrArg (d.sum (k+1) (d.graph k x)) hy).trans (d.recover _ _ _)
    eq ▸ Built.step k x y (assemble k y (d.passesBelow k p x y h hy))

end Data
end BKN.Strata
#print axioms BKN.Strata.Data.assemble
