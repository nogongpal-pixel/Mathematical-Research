module

public import MirrorPeriods.Moments.Coordinates

/-!
# The weak Hausdorff inequalities for complementary parameters
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

open Filter PowerSeries PowerSeries.WithPiTopology
open scoped Topology

structure Good (a : ℝ) (s : List ℝ) : Prop where
  base : Inside a
  rest : ∀ c ∈ s, Inside c ∧ a ≤ c

def family (s : List ℝ) (a : ℝ) := s ++ [a,1-a]

def deformList (s : List ℝ) (a q : ℝ) :=
  (s.map fun c => deform c q) ++ [deform a q, partner a q]

variable {s : List ℝ} {a c q : ℝ}

theorem Good.drop (h : Good a (c :: s)) : Good a s :=
  ⟨h.base, fun x hx => h.rest x (List.mem_cons_of_mem c hx)⟩

theorem Good.head (h : Good a (c :: s)) : Inside c ∧ a ≤ c :=
  h.rest c List.mem_cons_self

theorem Good.chart (h : Good a s) : Chart (deformList s a) (family s a) := by
  induction s with
  | nil => exact (chart_nil.cons (dir_partner h.base) h.base.sub).cons (dir_deform a) h.base.pos
  | cons c s ih => exact (ih h.drop).cons (dir_deform c) h.head.1.pos

theorem Good.model (h : Good a s) (hq : Inside q) :
    TruncatedLimit q (qLog q (deformList s a q)) := by
  apply (hq.partners h.base).model
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact ⟨hq.deform_param (h.rest y hy).1, deform_le hq (h.rest y hy).2⟩

theorem Good.nonnegative (h : Good a s) : Hausdorff (unitMap (family s a)) := by
  refine truncated_limit grid_tendsto h.chart.limit ?_ (logMap_zero _)
  exact grid_near.mono fun _ hq => ⟨hq, h.model hq⟩

end MirrorPeriods.Moments
