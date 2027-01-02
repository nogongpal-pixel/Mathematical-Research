/-
Model ID: GPT-6 (exact ID unavailable)
Feed actual Euclidean comparisons into the core priority and rank
induction. The interpretation of restrictions on modules is separate.
-/
import Chambers

noncomputable section
open scoped RealInnerProductSpace Classical
open BKN.WeightPass

namespace BKN.Directions

theorem threshold {n : ℕ} {k : ℕ → ℝ}
    (sorted : ∀ i j, i ≤ j → j < n → k i ≤ k j) (c : ℝ) (hc : 0 < c) (s : ℝ) :
    ∃ m, m ≤ n ∧ ∀ i, i < n → (i < m ↔ c * k i ≤ s) := by
  have ex : ∃ j, j = n ∨ s < c * k j := ⟨n,Or.inl rfl⟩
  let m := Nat.find ex
  refine ⟨m,Nat.find_min' ex (Or.inl rfl),fun i hi => ⟨fun e => ?_,fun e => ?_⟩⟩
  · exact le_of_not_gt (fun h => Nat.find_min ex e (Or.inr h))
  by_contra g
  have u : m ≤ i := Nat.le_of_not_lt g
  have r := (Nat.find_spec ex).resolve_left (Nat.ne_of_lt (lt_of_le_of_lt u hi))
  exact not_lt.mpr e (r.trans_le (mul_le_mul_of_nonneg_left (sorted m i u hi) hc.le))


namespace Apartment
variable {E I J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : Apartment E I J)

structure Cut where
  x : E
  k : ℝ
  norm : ‖x‖ = 1
  strict : ∀ j, a.wt j x ≠ k

variable [FiniteDimensional ℝ E] [Finite I] [Finite J]

def order (p : a.Cut) :=
  if h : p.x ∈ a.occupied then a.index (a.classify p.x h) + 1 else 0

theorem order_at (p : a.Cut) (h : p.x ∈ a.occupied) :
    a.order p = a.index (a.classify p.x h) + 1 := dif_pos h

theorem smaller (p : a.Cut) (d : a.Class) (h : ⟪a.v,p.x⟫ < a.grade d) :
    a.order p < a.index d + 1 :=
  if e : p.x ∈ a.occupied then
    (a.order_at p e).symm ▸ Nat.succ_lt_succ (a.drop d e h)
  else
    (show a.order p = 0 from dif_neg e).symm ▸ Nat.succ_pos _

/-- K d i j is the central direction space of layer j on tied level i,
transported back to the chosen apartment. Its zero layer is the
central space for the parabolic at the minimum. -/
structure Layout where
  ray : a.Class → Ray
  k : a.Class → ℕ → ℝ
  order : ∀ d i j, i ≤ j → j < (ray d).n → k d i ≤ k d j
  covers : ∀ d j, ∃ i, i < (ray d).n ∧ k d i = a.wt j (a.extreme d)
  K : a.Class → ℕ → ℕ → Submodule ℝ E
  inside : ∀ d i, i < (ray d).n → a.extreme d ∈ K d i 0
  chain : ∀ d i, i < (ray d).n → ∀ j, j < ((ray d).level i).tower.length →
    K d i 0 ≤ K d i j
  shift : ∀ d i, i < (ray d).n → ∀ j, j < ((ray d).level i).tower.length → j ≠ 0 →
    (K d i 0).starProjection a.v ≠ (K d i j).starProjection a.v
  s : ℝ
  ok : a.Cut → Prop

namespace Layout
variable {a} (l : a.Layout)

def u (d : a.Class) (i j : ℕ) := (l.K d i j).starProjection a.v

def split (d : a.Class) := threshold (l.order d) _ (a.positive d) l.s

def atRay (d : a.Class) : Ray :=
  { l.ray d with m := (l.split d).choose, count := (l.split d).choose_spec.1 }

omit [Finite I] [Finite J] in
theorem side (d : a.Class) (i : ℕ) (h : i < (l.ray d).n) :
    i < (l.atRay d).m ↔ a.grade d * l.k d i ≤ l.s :=
  (l.split d).choose_spec.2 i h

def family : Family where
  Dir := a.Cut
  Vertex := a.Class
  ok := l.ok
  bound := a.order
  «priority» d := a.index d + 1
  ray := l.atRay

/-- Only the module comparisons for specified selections are supplied.
The new direction, priorities, cut at the limiting weight and the
choice of adjacent gap are determined by the proofs. -/
structure Comparison : Prop where
  zero : ∀ p : a.Cut, p.x ∉ a.occupied → l.ok p
  empty : ∀ p : a.Cut, (∀ j, a.wt j p.x ≤ p.k) → l.ok p
  tie : ∀ (p : a.Cut) d j i, i < (l.ray d).n → l.k d i = a.wt j (a.extreme d) →
    a.Coarsens p.x (a.extreme d) → a.OnLevel p.x p.k (a.extreme d) j →
    ∃ f, ((l.ray d).level i).op.Pass f ∧ (((l.ray d).level i).regular f → l.ok p)
  stable : ∀ d i, i < (l.ray d).n → ((l.ray d).level i).tower.Stable
  restriction : ∀ d i, i < (l.ray d).n → ∀ j, j < ((l.ray d).level i).tower.length →
    ∀ p : a.Cut, Refines a.root a.wt (a.extreme d) (l.u d i j) p.x (l.k d i) l.s p.k →
    l.ok p → ((l.ray d).level i).Terms j
  all : ∀ d i, i < (l.ray d).n → 0 < ((l.ray d).level i).tower.length →
    (∀ r, a.wt r (a.extreme d) = l.k d i → a.wt r (l.u d i 0) ≤ l.s) →
    (l.ray d).gap i → ((l.ray d).level i).Terms 0
  none : ∀ d i, i < (l.ray d).n → 0 < ((l.ray d).level i).tower.length →
    (∀ r, a.wt r (a.extreme d) = l.k d i → l.s < a.wt r (l.u d i 0)) →
    (l.ray d).gap (i+1) → ((l.ray d).level i).Terms 0

namespace Comparison
variable {l} (h : l.Comparison)
include h

theorem close (p : a.Cut) :
    l.ok p ∨ ∃ d, a.index d + 1 ≤ a.order p ∧ (l.atRay d).Reads (l.ok p) :=
  if occ : p.x ∈ a.occupied then
    let d := a.classify p.x occ
    let hx : p.x ∈ a.region d := ⟨occ,rfl⟩
    let ⟨co,r⟩ := a.limit hx p.k
    match r with
    | .inl e => .inl (h.empty p e)
    | .inr ⟨j,hj⟩ =>
      let ⟨i,hi,z⟩ := l.covers d j
      .inr ⟨d,(a.order_at p occ).symm.le,.inr ⟨i,hi,h.tie p d j i hi z co hj⟩⟩
  else .inl (h.zero p occ)

omit [Finite I] [Finite J] in
theorem adjacent (d : a.Class) (i : ℕ) (hi : i < (l.ray d).n)
    (len : 0 < ((l.ray d).level i).tower.length)
    (e : l.u d i 0 = a.grade d • a.extreme d) :
    (l.atRay d).Adjacent i → ((l.ray d).level i).Terms 0 :=
  fun w => match w with
    | .inl ⟨z,g⟩ => h.all d i hi len (fun r hr =>
        (parallel e (a.wt r) hr).le.trans ((l.side d i hi).mp z)) g
    | .inr ⟨z,g⟩ => h.none d i hi len (fun r hr =>
        (lt_of_not_ge (fun s => not_lt.mpr z ((l.side d i hi).mpr s))).trans_eq
          (parallel e (a.wt r) hr).symm) g

theorem terms (d : a.Class) (i : ℕ) (hi : i < (l.ray d).n) (j : ℕ)
    (hj : j < ((l.ray d).level i).tower.length) :
    (j = 0 ∧ ((l.atRay d).Adjacent i → ((l.ray d).level i).Terms j)) ∨
    ∃ p : a.Cut, a.order p < a.index d + 1 ∧ (l.ok p → ((l.ray d).level i).Terms j) :=
  if e : l.u d i j = a.grade d • a.extreme d then
    let eq : j = 0 := Classical.byContradiction fun ne =>
      projection_ne _ _ (l.chain d i hi j hj) (l.inside d i hi)
        (l.shift d i hi j hj ne) _ e
    .inl ⟨eq,eq.symm ▸ h.adjacent d i hi (eq ▸ hj) (eq ▸ e)⟩
  else
    let mem := l.chain d i hi j hj (l.inside d i hi)
    let ⟨y,m,unitY,_,lt,r⟩ := viaProjection a.root a.wt (l.k d i) l.s (l.K d i j)
      (a.unitExtreme d) mem (a.positive d) e
    let p : a.Cut := ⟨y,m,unitY,fun j => (r.2 j).2⟩
    .inr ⟨p,a.smaller p d lt,h.restriction d i hi j hj p r⟩

theorem inputs : l.family.Inputs :=
  ⟨h.close,h.stable,h.terms⟩

theorem strict (p : a.Cut) : l.ok p := l.family.allCuts h.inputs p

end Comparison
end Layout
end Apartment

/-- A rank induction in which the apartments, multiplicities and
coefficient objects may change at every rank. -/
structure Block where
  E : Type
  I : Type
  J : Type
  [normed : NormedAddCommGroup E]
  [real : InnerProductSpace ℝ E]
  [fd : FiniteDimensional ℝ E]
  [fi : Finite I]
  [fj : Finite J]
  a : Apartment E I J
  l : a.Layout

attribute [instance] Block.normed Block.real Block.fd Block.fi Block.fj

structure Ranks where
  D : Type
  rank : D → ℕ
  blocks : D → Block
  atRank : ∀ d, (∀ d', rank d' < rank d → ∀ p, (blocks d').l.ok p) →
    (blocks d).l.Comparison

namespace Ranks
variable (s : Ranks)

def system : WeightPass.System where
  D := s.D
  rank := s.rank
  family d := (s.blocks d).l.family
  prepare d h := (s.atRank d h).inputs

theorem all (d : s.D) (p : (s.blocks d).a.Cut) : (s.blocks d).l.ok p :=
  s.system.allRanks d p

end Ranks
end BKN.Directions

#print axioms BKN.Directions.threshold
#print axioms BKN.Directions.Apartment.Layout.Comparison.close
#print axioms BKN.Directions.Apartment.Layout.Comparison.terms
#print axioms BKN.Directions.Apartment.Layout.Comparison.strict
#print axioms BKN.Directions.Ranks.all
