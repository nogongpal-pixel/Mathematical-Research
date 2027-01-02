/-
Model ID: GPT-6 (exact ID unavailable)
A minimum on each nonempty system of signs. The selected weights at
an occupied direction have a precise reading at the limiting direction.
-/
import Directions
import WeightPass
import Mathlib.Topology.Order.Compact

noncomputable section
open Filter Topology Set
open scoped RealInnerProductSpace
namespace BKN.Directions
variable {E I J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Occupancy can depend arbitrarily on the actual support. Strict
positivity on nonzero limiting directions is the discrete-series input. -/
structure Apartment (E I J : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  root : I → E →ₗ[ℝ] ℝ
  wt : J → E →ₗ[ℝ] ℝ
  v : E
  occupied : Set E
  norm : ∀ x ∈ occupied, ‖x‖ = 1
  pos : ∀ x ∈ closure occupied, 0 < ⟪v,x⟫

namespace Apartment
variable (a : Apartment E I J)

abbrev Signs (I J : Type) := (I → Bool × Bool) × (J → J → Bool)

def signs (x : E) : Signs I J :=
  (fun i => (decide (0 < a.root i x),decide (a.root i x < 0)),
   fun j k => decide (a.wt j x < a.wt k x))

abbrev Class := ↥(a.signs '' a.occupied)

def region (d : a.Class) := {y | y ∈ a.occupied ∧ a.signs y = d.val}

theorem nonempty (d : a.Class) : (a.region d).Nonempty :=
  let ⟨x,hx,e⟩ := d.property
  ⟨x,hx,e⟩

theorem contained (d : a.Class) : a.region d ⊆ Metric.sphere 0 1 :=
  fun y hy => (mem_sphere_zero_iff_norm).mpr (a.norm y hy.1)

variable [FiniteDimensional ℝ E]

theorem least (d : a.Class) : ∃ x ∈ closure (a.region d),
    IsMinOn (fun y => ⟪a.v,y⟫) (closure (a.region d)) x :=
  ((isCompact_sphere (0:E) 1).closure_of_subset (a.contained d)).exists_isMinOn
    (a.nonempty d).closure (continuous_const.inner continuous_id).continuousOn

def extreme (d : a.Class) := Classical.choose (a.least d)

def grade (d : a.Class) := ⟪a.v,a.extreme d⟫

theorem here (d : a.Class) : a.extreme d ∈ closure (a.region d) :=
  (Classical.choose_spec (a.least d)).1

theorem below (d : a.Class) {y : E} (hy : y ∈ a.region d) :
    a.grade d ≤ ⟪a.v,y⟫ := (Classical.choose_spec (a.least d)).2 (subset_closure hy)

theorem unitExtreme (d : a.Class) : ‖a.extreme d‖ = 1 :=
  mem_sphere_zero_iff_norm.mp ((isCompact_sphere (0:E) 1).isClosed.closure_subset_iff.mpr
    (a.contained d) (a.here d))

theorem positive (d : a.Class) : 0 < a.grade d :=
  a.pos _ (closure_mono (show a.region d ⊆ a.occupied from fun _ h => h.1) (a.here d))

variable [Finite I] [Finite J]
open scoped Classical

def values (d : a.Class) : Finset ℝ :=
  let _ := Fintype.ofFinite a.Class
  (Finset.univ.image a.grade).filter (· < a.grade d)

def index (d : a.Class) := (a.values d).card

theorem mem_values (d : a.Class) (r : ℝ) :
    r ∈ a.values d ↔ (∃ e, a.grade e = r) ∧ r < a.grade d := by
  simp [values]

theorem less {d e : a.Class} (h : a.grade d < a.grade e) :
    a.index d < a.index e :=
  Finset.card_lt_card
    ⟨fun x hx =>
      let g := (a.mem_values d x).mp hx
      (a.mem_values e x).mpr ⟨g.1,g.2.trans h⟩,
     fun f =>
      let z := (a.mem_values e (a.grade d)).mpr ⟨⟨d,rfl⟩,h⟩
      lt_irrefl _ ((a.mem_values d _).mp (f z)).2⟩

omit [Finite I] [Finite J] [FiniteDimensional ℝ E] in
def classify (x : E) (hx : x ∈ a.occupied) : a.Class := ⟨a.signs x,x,hx,rfl⟩

theorem drop (d : a.Class) {y : E} (hy : y ∈ a.occupied) (h : ⟪a.v,y⟫ < a.grade d) :
    a.index (a.classify y hy) < a.index d :=
  a.less ((a.below _ (show y ∈ a.region (a.classify y hy) from ⟨hy,rfl⟩)).trans_lt h)

omit [Finite I] [Finite J] in
theorem weak {d : a.Class} {x : E} (hx : x ∈ a.region d) {j k : J}
    (h : a.wt j x < a.wt k x) :
    a.wt j (a.extreme d) ≤ a.wt k (a.extreme d) :=
  let closed := isClosed_le (a.wt j).continuous_of_finiteDimensional
    (a.wt k).continuous_of_finiteDimensional
  let incl : a.region d ⊆ {y | a.wt j y ≤ a.wt k y} := fun _ hy =>
    let z := congrFun (congrFun (congrArg Prod.snd (hx.2.trans hy.2.symm)) j) k
    le_of_lt (decide_eq_decide.mp z |>.mp h)
  closed.closure_subset_iff.mpr incl (a.here d)

/-- Every strictly signed root at the limit has that same sign before
passage to the coarser parabolic. -/
def Coarsens (x y : E) :=
  ∀ i, (0 < a.root i y → 0 < a.root i x) ∧ (a.root i y < 0 → a.root i x < 0)

omit [Finite I] [Finite J] in
theorem coarsens {d : a.Class} {x : E} (hx : x ∈ a.region d) :
    a.Coarsens x (a.extreme d) :=
  fun i =>
    let cont := (a.root i).continuous_of_finiteDimensional
    let stable := fun y (hy : y ∈ a.region d) =>
      congrFun (congrArg Prod.fst (hx.2.trans hy.2.symm)) i
    ⟨fun e => Classical.byContradiction fun h =>
      let sub : a.region d ⊆ {y | a.root i y ≤ 0} :=
        fun y hy => le_of_not_gt (mt (decide_eq_decide.mp
          (congrArg Prod.fst (stable y hy))).mpr h)
      let le := (isClosed_le cont continuous_const).closure_subset_iff.mpr sub (a.here d)
      (not_lt.mpr le) e,
     fun e => Classical.byContradiction fun h =>
      let sub : a.region d ⊆ {y | 0 ≤ a.root i y} :=
        fun y hy => le_of_not_gt (mt (decide_eq_decide.mp
          (congrArg Prod.snd (stable y hy))).mpr h)
      let le := (isClosed_le continuous_const cont).closure_subset_iff.mpr sub (a.here d)
      (not_lt.mpr le) e⟩

def OnLevel (x : E) (k : ℝ) (y : E) (j : J) :=
  ∀ r, k < a.wt r x ↔ a.wt j y < a.wt r y ∨ (a.wt r y = a.wt j y ∧ k < a.wt r x)

omit [Finite I] in
theorem tied {d : a.Class} {x : E} (hx : x ∈ a.region d) (k : ℝ)
    (some : ∃ j, k < a.wt j x) : ∃ j, a.OnLevel x k (a.extreme d) j := by
  let y := a.extreme d
  let S := {j // k < a.wt j x}
  haveI : Nonempty S := ⟨⟨some.choose,some.choose_spec⟩⟩
  obtain ⟨j,hj⟩ := Finite.exists_min (fun r : S => a.wt r.val y)
  refine ⟨j.val,fun r => ⟨fun hr => ?_,?_⟩⟩
  · exact (hj ⟨r,hr⟩).lt_or_eq.imp_right (fun e => ⟨e.symm,hr⟩)
  rintro (gt|e)
  · exact lt_of_not_ge (fun h => (not_le.mpr gt) (a.weak hx (h.trans_lt j.property)))
  exact e.2

/- Only the original comparison within the tied level survives. -/
omit [Finite I] in
theorem limit {d : a.Class} {x : E} (hx : x ∈ a.region d) (k : ℝ) :
    a.Coarsens x (a.extreme d) ∧
    ((∀ j, a.wt j x ≤ k) ∨ ∃ j, a.OnLevel x k (a.extreme d) j) :=
  ⟨a.coarsens hx, or_iff_not_imp_left.mpr (fun h =>
    a.tied hx k (let ⟨j,e⟩ := not_forall.mp h
                 ⟨j,lt_of_not_ge e⟩))⟩

end Apartment
end BKN.Directions

#print axioms BKN.Directions.Apartment.least
#print axioms BKN.Directions.Apartment.drop
#print axioms BKN.Directions.Apartment.limit
