import AzumaCenter

/-! A deterministic witness for failure may select a different raw
process and horizon on each failed path. At most (2k+1)^5 such tests
are needed as an input bound; duplicates do not affect the proof. -/

namespace QueensAzuma
open QueensGrowth

structure Observation (α : Type) where
  n : Nat
  B : Nat
  L : Nat
  T : Nat
  s : Nat
  δ : Nat → List α → Int

variable {α : Type}

/-- Requirements on the raw increments and numerical parameters only. -/
structure Observation.Valid (ps : List (List α)) (h : Nat) (e : Observation α) : Prop where
  adapted : Adapted ps e.n e.δ
  jump : ∀ i < e.n, ∀ p ∈ ps, (e.δ i p).natAbs ≤ e.B
  base : 2*e.B < e.L
  budget : 2*e.s*((2*e.B)*(2*e.B)) ≤ e.L*e.L
  time : e.n ≤ e.s*h
  size : 2*h*e.L ≤ e.T

variable [DecidableEq α] {ps : List (List α)} {w : List α → Nat}
  {bad : List α → Bool} {k : Nat}

def Observation.hit (ps : List (List α)) (w : List α → Nat) (e : Observation α) :=
  excursion (compensated ps w e.n e.δ) e.n (denominator ps w e.n * e.T)

def Concentrated (ps : List (List α)) (w : List α → Nat) (bad : List α → Bool) (k : Nat) : Prop :=
  ∃ events : List (Observation α), events.length ≤ (2*k+1)^5 ∧
    (∀ e ∈ events, Observation.Valid ps (8*width k) e) ∧
    ∀ p ∈ ps, bad p → ∃ e ∈ events, Observation.hit ps w e p

theorem Concentrated.rare (h : Concentrated ps w bad k) (pos : ∀ p ∈ ps, 0 < w p) :
    ((ps.filter bad).map w).sum * (width k * width k) ≤ (ps.map w).sum := by
  obtain ⟨events,count,good,cover⟩ := h
  refine rare_union (hit := Observation.hit ps w) cover ?_ (event_budget count)
  intro e he
  have v := good e he
  exact tail_of_adapted pos v.adapted v.jump v.base v.budget v.time v.size

#print axioms Concentrated.rare
end QueensAzuma
