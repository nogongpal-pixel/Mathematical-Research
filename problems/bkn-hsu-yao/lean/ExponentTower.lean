/-
Model ID: GPT-6 (exact ID unavailable)
Formal coefficient lifting through successive exponent ideals.
The presentation of a normalized layer and the outside maps are
data. Proofs below remove the denominators, construct the sum of
lifts, and transport regularity to any additive target.
-/
import LayerTest
namespace BKN.ExponentTower
open BKN.LayerTest

structure Ops where
  F : Type
  zero : F
  plus : F → F → F
  sub : F → F → F
  recover : ∀ f g, plus g (sub f g) = f
  Pass : F → Prop
  difference : ∀ f g, Pass f → Pass g → Pass (sub f g)

namespace Ops
variable (s : Ops)

/-- The layer numerator is for Γ⁻¹ times the projected operator. Both
representations in 'frac' and 'series' restore Γ in the middle.
The element of the quotient need not be in the current ideal unless
all the preceding projections vanish. -/
structure Layer where
  b : Diagram
  Q : Type
  zero : Q
  proj : s.F → Q
  cancel : ∀ f g, proj f = proj g → proj (s.sub f g) = zero
  denom : s.F → Nat → b.R
  order : s.F → Nat
  atoms : s.F → Nat → List b.Atom
  frac : (Nat → b.R) → (Nat → b.A) → Q
  series : (Nat → b.A) → Q
  lift : (Nat → b.C) → s.F
  restore : ∀ x, proj (lift x) = series (fun j => b.assemble.apply (x j))
  divide : ∀ f y, (∀ j, b.a.mul (denom f) y j = b.value (atoms f j)) →
    frac (denom f) (fun j => b.value (atoms f j)) = series y

/-- The filtration is finite, with a total indexing function for
convenience. Only the indices strictly below 'length' have obligations. -/
structure Filtration where
  length : Nat
  layer : Nat → s.Layer

namespace Filtration
variable {s} (t : s.Filtration)

def Below (i : Nat) (f : s.F) :=
  ∀ j, j < i → (t.layer j).proj f = (t.layer j).zero

/-- Representation-theoretic inputs. 'present' is membership in the
ideal layer AeA. 'test' is regularity on its formal inducing families,
after the string identity. No divisibility in the layer is assumed. -/
structure Exact : Prop where
  final : ∀ f, t.Below t.length f → f = s.zero
  lower : ∀ i, i < t.length → ∀ x, t.Below i ((t.layer i).lift x)
  present : ∀ i, i < t.length → ∀ f, t.Below i f →
    let l := t.layer i
    l.proj f = l.frac (l.denom f) (fun j => l.b.value (l.atoms f j))
  pivots : ∀ i, i < t.length → ∀ f, t.Below i f →
    let l := t.layer i
    l.b.d.Pivot (l.denom f) (l.order f) ∧ l.b.k.Pivot (l.denom f) (l.order f)
  test : ∀ i, i < t.length → ∀ f, t.Below i f → s.Pass f →
    let l := t.layer i
    ∃ y, ∀ n, l.b.e.mul (l.denom f) y n = l.b.observe.apply (l.b.value (l.atoms f n))

inductive Built : s.F → Prop where
  | zero : Built s.zero
  | step (i : Nat) (hi : i < t.length) (x : Nat → (t.layer i).b.C) (g : s.F) :
      Built g → Built (s.plus ((t.layer i).lift x) g)

theorem remove (e : t.Exact) (i : Nat) (hi : i < t.length)
    (f : s.F) (lo : t.Below i f) (hf : s.Pass f) :
    ∃ x, t.Below (i+1) (s.sub f ((t.layer i).lift x)) :=
  let ⟨y,hy⟩ := e.test i hi f lo hf
  let l := t.layer i
  let ⟨p,q⟩ := e.pivots i hi f lo
  let w := l.b.regular p q (l.atoms f) y hy
  let x := fun j => l.b.read (y j)
  let z := l.divide f (fun j => l.b.assemble.apply (x j)) w.2
  let eq := (e.present i hi f lo).trans (z.trans (l.restore x).symm)
  ⟨x,fun j hj =>
    (t.layer j).cancel _ _ (match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
      | .inl g => (lo j g).trans (e.lower i hi x j g).symm
      | .inr g => g.symm ▸ eq)⟩

def Stable := ∀ i, i < t.length → ∀ x, s.Pass ((t.layer i).lift x)

private theorem spanFrom (e : t.Exact) (h : t.Stable) :
    ∀ n i, i+n = t.length → ∀ f, t.Below i f → s.Pass f → t.Built f
  | 0, _, a, f, lo, _ =>
    let eq := e.final f (a ▸ lo)
    eq.symm ▸ Built.zero
  | n+1, i, a, f, lo, hf =>
    let hi := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right i n)) (Nat.le_of_eq a)
    let ⟨x,hx⟩ := t.remove e i hi f lo hf
    let g := (t.layer i).lift x
    let w := spanFrom e h n (i+1) ((Nat.succ_add i n).trans a) (s.sub f g) hx
      (s.difference _ _ hf (h i hi x))
    (s.recover f g) ▸ Built.step i hi x _ w

theorem span (e : t.Exact) (h : t.Stable) (f : s.F) (hf : s.Pass f) : t.Built f :=
  t.spanFrom e h t.length 0 (Nat.zero_add _) f
    (fun i hi => False.elim (Nat.not_lt_zero i hi)) hf

theorem transfer (e : t.Exact) (h : t.Stable) (Reg : s.F → Prop)
    (initial : Reg s.zero)
    (sum : ∀ f g, Reg f → Reg g → Reg (s.plus f g))
    (terms : ∀ i, i < t.length → ∀ x, Reg ((t.layer i).lift x)) :
    ∀ f, s.Pass f → Reg f :=
  fun f hf => Built.rec (motive := fun y _ => Reg y) initial
    (fun i hi x g _ h' => sum _ g (terms i hi x) h') (t.span e h f hf)

end Filtration
end Ops
end BKN.ExponentTower

#print axioms BKN.ExponentTower.Ops.Filtration.remove
#print axioms BKN.ExponentTower.Ops.Filtration.span
#print axioms BKN.ExponentTower.Ops.Filtration.transfer
