import K3.ConeChain
import K3.ConeLines
import K3.ConeVertices

/-! The energy estimate from comparison interfaces alone. The true diagram
enters through support maximizers that are selected by the proof. -/
noncomputable section
open Posture MeasureTheory
namespace K3.Cone

variable {k : ℕ} {v : Point k → ℝ} {g : Energy.Graph}
  {label : Fin g.n ≃ Point k}

/-- Geometric data of one open triangle over one site interface. For
a degenerate triangle the region can be empty. The base endpoint is
allowed to be a multiple tie. Interior generators use only two labels. -/
structure Wedge (v : Point k → ℝ) (i j : Point k) (w : ℝ) (a : Fin 4) (y : Boundary) where
  base : Boundary
  touch₁ : base ∈ cell v i
  touch₂ : base ∈ cell v j
  region : Set Boundary
  measurable : MeasurableSet region
  triangle : Facet.Triangle i j w base y region
  t : Boundary → ℝ
  z : Boundary → Boundary
  inside : ∀ x ∈ region, 0 < t x ∧ t x < 1
  line : ∀ x ∈ region, ∀ m, x m = (1 - t x) * z x m + t x * y m
  winners : ∀ x ∈ region, ∀ p, z x ∈ cell v p ↔ p = i ∨ p = j
  openSide : ∀ x ∈ region, ∀ m, z x m = 0 ↔ m = a

theorem Wedge.facet {i j : Point k} {w : ℝ} {a : Fin 4} {y : Boundary}
    (T : Wedge v i j w a y) (hy : y a = 0) (x : Boundary) (hx : x ∈ T.region)
    (m : Fin 4) : x m = 0 ↔ m = a := by
  rw [T.line x hx]
  constructor
  · intro h
    apply (T.openSide x hx m).mp
    have hh := (le_add_of_nonneg_right (mul_nonneg (T.inside x hx).1.le (y.nonneg m))).trans_eq h
    exact le_antisymm (nonpos_of_mul_nonpos_right hh (sub_pos.mpr (T.inside x hx).2))
      ((T.z x).nonneg m)
  · rintro rfl
    rw [hy, (T.openSide x hx _).mpr rfl, mul_zero, mul_zero, add_zero]

/-- The edges are oriented once per target facet. A seam whose jump is
zero can be excluded by setting live to false. -/
structure Interfaces (g : Energy.Graph) (label : Fin g.n ≃ Point k) (v : Point k → ℝ) where
  cells : ∀ i, (cell v i).Nonempty
  live : Fin g.m → Prop
  seam : ∀ e, ¬live e → g.jump (difference v label) e = 0
  face : Fin g.m → Fin 4
  src : ∀ e, live e → ∀ a, label (g.src e) a ≤ label (g.src e) (face e)
  dst : ∀ e, live e → ∀ a, label (g.dst e) a ≤ label (g.dst e) (face e)
  distinct : ∀ e, live e → g.src e ≠ g.dst e
  unique : ∀ e f, live e → live f → face e = face f →
    ((g.src f = g.src e ∧ g.dst f = g.dst e) ∨
     (g.src f = g.dst e ∧ g.dst f = g.src e)) → e = f
  wedge : ∀ e, live e → ∀ y : Boundary, y (face e) = 0 →
      Wedge v (label (g.src e)) (label (g.dst e)) (g.w e) (face e) y


namespace Interfaces
variable [NeZero k] (H : Interfaces g label v)

def knots (e : Fin g.m) :
    Knots (label (g.src e)) (label (g.dst e)) (fun y => H.live e → y (H.face e) = 0) := by
  apply Classical.choice
  by_cases he : H.live e
  · obtain ⟨s,hf,hs⟩ := exists_face_supports k (H.face e)
    exact knots_of_finite_supports _ _ (s := s) (fun y hy _ => hf y hy)
      (fun _ ht ht' => hs _ (along_max _ _ _ (H.src e he) (H.dst e he) ht ht'))
  · obtain ⟨s,hs⟩ := exists_supports k
    exact knots_of_finite_supports _ _ (s := s) (fun _ _ h => (he h).elim)
      (fun _ _ _ => hs _)

open scoped Classical in
def count (e : Fin g.m) := if H.live e then (H.knots e).n else 0

theorem live_of_pos (e : Fin g.m) (h : H.count e ≠ 0) : H.live e := by
  by_contra h'
  exact h (by simp [count,h'])

theorem liveAt (s : Segment H.count) : H.live s.1 :=
  H.live_of_pos _ (Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt s.2.isLt))

theorem inRange (s : Segment H.count) : s.2.val < (H.knots s.1).n := by
  simpa only [count, ite_eq_left (H.liveAt s)] using s.2.isLt

def apex (s : Segment H.count) := (H.knots s.1).y s.2

theorem apex_on (s : Segment H.count) : H.apex s (H.face s.1) = 0 :=
  (H.knots s.1).face _ (H.inRange s) (H.liveAt s)

def triangle (s : Segment H.count) :=
  H.wedge s.1 (H.liveAt s) (H.apex s) (H.apex_on s)


theorem segments_unique (x : Boundary) (s : Segment H.count) (hs : x ∈ (H.triangle s).region)
    (t : Segment H.count) (ht : x ∈ (H.triangle t).region)
    (h : (label (g.src t.1) = label (g.src s.1) ∧ label (g.dst t.1) = label (g.dst s.1)) ∨
         (label (g.src t.1) = label (g.dst s.1) ∧ label (g.dst t.1) = label (g.src s.1)))
    (hp : projection (label (g.src t.1)) (label (g.dst t.1)) (H.apex s) =
         projection (label (g.src t.1)) (label (g.dst t.1)) (H.apex t)) : s = t := by
  have hf : H.face s.1 = H.face t.1 :=
    ((H.triangle t).facet (H.apex_on t) x ht _).mp
      (((H.triangle s).facet (H.apex_on s) x hs _).mpr rfl)
  simp only [Equiv.apply_eq_iff_eq] at h
  have he := H.unique s.1 t.1 (H.liveAt s) (H.liveAt t) hf h
  obtain ⟨e,i⟩ := s
  obtain ⟨f,j⟩ := t
  change e = f at he
  subst f
  exact congrArg (Sigma.mk e) (Fin.ext
    ((H.knots e).unique _ (H.inRange ⟨e,i⟩) _ (H.inRange ⟨e,j⟩) hp))

def geometry : Geometry v (Segment H.count) where
  cells := H.cells
  i s := label (g.src s.1)
  j s := label (g.dst s.1)
  distinct s := fun h => H.distinct s.1 (H.liveAt s) (label.injective h)
  a s := (H.knots s.1).u s.2
  b s := (H.knots s.1).u (s.2.val+1)
  lo s := (H.knots s.1).lo _ (H.inRange s)
  lt s := (H.knots s.1).step _ (H.inRange s)
  hi s := (H.knots s.1).hi _ (H.inRange s)
  region s := (H.triangle s).region
  measurable s := (H.triangle s).measurable
  y := H.apex
  t x s := (H.triangle s).t x
  z x s := (H.triangle s).z x
  inside x s := (H.triangle s).inside x
  line x s := (H.triangle s).line x
  winners x s := (H.triangle s).winners x
  support s := (H.knots s.1).support _ (H.inRange s)
  unique := H.segments_unique


def polygonal : Polygonal g label v where
  n := H.count
  G := H.geometry
  u e := (H.knots e).u
  first e := (H.knots e).first
  last e he := by simpa [count,H.live_of_pos e he] using (H.knots e).last
  seam e he := H.seam e (fun h => (H.knots e).pos.ne'
    (by simpa [count,h] using he))
  src _ := rfl
  dst _ := rfl
  lo _ := rfl
  hi _ := rfl
  base s := (H.triangle s).base
  touch₁ s := (H.triangle s).touch₁
  touch₂ s := (H.triangle s).touch₂
  triangle s := (H.triangle s).triangle

include H in
theorem stable (ht : NoTies v) :
    g.energy (difference v label) ≤
      2 * ∑ i, difference v label i * residual v (label i) :=
  H.polygonal.stable ht

end Interfaces
end K3.Cone

