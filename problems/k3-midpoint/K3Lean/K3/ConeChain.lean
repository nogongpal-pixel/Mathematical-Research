import K3.ConeMeasure
import K3.ConeGeometry

/-! Building the abstract subdivision from a finite list of breakpoints
on each dual edge, retaining the original probability normalization. -/
noncomputable section
open Posture MeasureTheory Finset
namespace K3.Cone

variable {k : ℕ} {v : Point k → ℝ} {g : Energy.Graph}
  {label : Fin g.n ≃ Point k} {α : Type}

/-- A subdivision index records its parent edge and the interval number. -/
abbrev Segment {m : ℕ} (n : Fin m → ℕ) := Σ e, Fin (n e)

/-- Empty chains handle symmetry seams, whose jumps vanish identically.
At nonempty edges the nodes run from the source to the destination. -/
structure Chain (g : Energy.Graph) (label : Fin g.n ≃ Point k)
    (n : Fin g.m → ℕ) (I : Incidence v α (Segment n)) where
  u : Fin g.m → ℕ → ℝ
  node : Fin g.m → ℕ → α
  first : ∀ e, u e 0 = 0
  last : ∀ e, u e (n e) ≤ 1
  step : ∀ e j, j < n e → u e j ≤ u e (j+1)
  start : ∀ e, node e 0 = I.emb (label (g.src e))
  stop : ∀ e, n e ≠ 0 → node e (n e) = I.emb (label (g.dst e))
  seam : ∀ e, n e = 0 → g.jump (difference v label) e = 0
  left : ∀ e (j : Fin (n e)), I.A ⟨e,j⟩ = node e j
  right : ∀ e (j : Fin (n e)), I.B ⟨e,j⟩ = node e (j.val+1)

namespace Chain

variable {n : Fin g.m → ℕ} {I : Incidence v α (Segment n)}

def index (n : Fin g.m → ℕ) (e : Fin g.m) : Fin (n e) ↪ Segment n :=
  ⟨fun j => ⟨e,j⟩, fun _ _ h => by simpa using h⟩

def fiber (n : Fin g.m → ℕ) (e : Fin g.m) : Finset (Segment n) :=
  univ.map (index n e)

theorem member {e : Fin g.m} {i : Segment n} (hi : i ∈ fiber n e) : i.1 = e := by
  obtain ⟨j, _, rfl⟩ := mem_map.mp hi
  rfl

theorem disjoint (n : Fin g.m → ℕ) :
    Set.PairwiseDisjoint (↑(univ : Finset (Fin g.m))) (fiber n) := by
  intro e _ f _ h
  exact Finset.disjoint_left.mpr fun _ hi hj => h ((member hi).symm.trans (member hj))

def fraction (C : Chain g label n I) (i : Segment n) :=
  C.u i.1 (i.2.val+1) - C.u i.1 i.2

theorem fraction_nonneg (C : Chain g label n I) (i : Segment n) : 0 ≤ C.fraction i :=
  sub_nonneg.mpr (C.step i.1 i.2 i.2.isLt)

theorem lengths (C : Chain g label n I) (e : Fin g.m) :
    ∑ i ∈ fiber n e, C.fraction i ≤ 1 := by
  rw [fiber, Finset.sum_map]
  change ∑ j : Fin (n e), (C.u e (j.val+1) - C.u e j.val) ≤ 1
  rw [Fin.sum_univ_eq_sum_range (fun j => C.u e (j+1) - C.u e j),
    Finset.sum_range_sub, C.first, sub_zero]
  exact C.last e

theorem telescope (C : Chain g label n I) (e : Fin g.m) :
    2 * g.jump (difference v label) e = ∑ i ∈ fiber n e, I.jump i := by
  rw [fiber, Finset.sum_map]
  have hi (j : Fin (n e)) : I.jump (index n e j) =
      I.d (C.node e j.val) - I.d (C.node e (j.val+1)) := by
    change I.d (I.A ⟨e,j⟩) - I.d (I.B ⟨e,j⟩) = _
    rw [C.left, C.right]
  simp_rw [hi]
  rw [Fin.sum_univ_eq_sum_range (fun j => I.d (C.node e j) - I.d (C.node e (j+1))),
    Finset.sum_range_sub' (fun j => I.d (C.node e j))]
  by_cases h : n e = 0
  · rw [h, sub_self, C.seam e h, mul_zero]
  · rw [C.start, C.stop e h, I.change, I.change, Energy.Graph.jump, difference, difference]
    ring

def assemble (C : Chain g label n I)
    (area : ∀ i, g.w i.1 * |I.jump i| ≤ 8 * C.fraction i * μ.real (I.region i)) :
    Subdivision g label I where
  pieces := fiber n
  separate := disjoint n
  fraction := C.fraction
  nonneg _ i _ := C.fraction_nonneg i
  lengths := C.lengths
  telescope := C.telescope
  area e i hi := by simpa only [member hi] using area i

end Chain


namespace Facet

/-- The chart forgets one zero coordinate and one redundant coordinate. -/
def xy (σ : Equiv.Perm (Fin 4)) (x : Boundary) : ℝ × ℝ := (x (σ 1), x (σ 2))

def delta (i j : Point k) (a : Fin 4) := coord j a - coord i a

def grad (σ : Equiv.Perm (Fin 4)) (i j : Point k) : ℝ × ℝ :=
  (delta i j (σ 1) - delta i j (σ 3), delta i j (σ 2) - delta i j (σ 3))

def rot (p : ℝ × ℝ) (w : ℝ) : ℝ × ℝ := (-w * p.2, w * p.1)

theorem price (σ : Equiv.Perm (Fin 4)) (i j : Point k) (x : Boundary)
    (hx : x (σ 0) = 0) :
    pairing (coord j) x - pairing (coord i) x =
      2 * (delta i j (σ 3) + (grad σ i j).1 * (xy σ x).1 +
        (grad σ i j).2 * (xy σ x).2) := by
  have hsum := (Equiv.sum_comp σ (fun a => x a)).trans x.sum_eq_one
  simp only [Fin.sum_univ_four, hx, zero_add] at hsum
  have he : x (σ 3) = 1 - x (σ 1) - x (σ 2) := by linarith
  unfold pairing
  rw [← Equiv.sum_comp σ (fun a => coord j a * x a),
      ← Equiv.sum_comp σ (fun a => coord i a * x a)]
  simp only [Fin.sum_univ_four, hx, he, grad, xy, delta]
  ring

/-- Twice the oriented Euclidean area of the triangle in the free coordinates. -/
def signed (σ : Equiv.Perm (Fin 4)) (z z' y : Boundary) :=
  Energy.det (xy σ z' - xy σ z) (xy σ y - xy σ z)

theorem det_eq (σ : Equiv.Perm (Fin 4)) {i j : Point k} {w : ℝ}
    {z z' y : Boundary} (hz : z (σ 0) = 0) (hy : y (σ 0) = 0)
    (hside : xy σ z' - xy σ z = rot (grad σ i j) w) :
    w * ((pairing (coord j) y - pairing (coord i) y) -
          (pairing (coord j) z - pairing (coord i) z)) = -2 * signed σ z z' y := by
  rw [price σ i j y hy, price σ i j z hz, signed, hside]
  simp only [rot, Energy.det, Prod.fst_sub, Prod.snd_sub]
  ring

/-- The triangle mass condition is independent of the two weights. -/
structure Triangle (i j : Point k) (w : ℝ) (z y : Boundary) (R : Set Boundary) where
  σ : Equiv.Perm (Fin 4)
  z' : Boundary
  baseOn : z (σ 0) = 0
  endOn : z' (σ 0) = 0
  apexOn : y (σ 0) = 0
  side : xy σ z' - xy σ z = rot (grad σ i j) w
  mass : |signed σ z z' y| ≤ 4 * μ.real R

theorem Triangle.bound {i j : Point k} {w : ℝ}
    {z y : Boundary} {R : Set Boundary} (T : Triangle i j w z y R)
    (hw : 0 < w) {b t : ℝ} (ht : 0 ≤ t)
    (hb : b = t * ((pairing (coord j) y - pairing (coord i) y) -
                   (pairing (coord j) z - pairing (coord i) z))) :
    w * |b| ≤ 8 * t * μ.real R := by
  rw [← abs_of_pos hw, ← abs_mul, hb, mul_left_comm w t,
    det_eq T.σ T.baseOn T.apexOn T.side, abs_mul, abs_of_nonneg ht,
    abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [mul_le_mul_of_nonneg_left T.mass ht]

end Facet


/-- Per-edge knots of the true envelope and elementary geometric data.
A zero jump may be represented by an empty chain. Triangles are specified
by their base endpoints, apex, chart and mass in that chart. -/
structure Polygonal (g : Energy.Graph) (label : Fin g.n ≃ Point k)
    (v : Point k → ℝ) where
  n : Fin g.m → ℕ
  G : Geometry v (Segment n)
  u : Fin g.m → ℕ → ℝ
  first : ∀ e, u e 0 = 0
  last : ∀ e, n e ≠ 0 → u e (n e) = 1
  seam : ∀ e, n e = 0 → g.jump (difference v label) e = 0
  src : ∀ s, G.i s = label (g.src s.1)
  dst : ∀ s, G.j s = label (g.dst s.1)
  lo : ∀ s, G.a s = u s.1 s.2
  hi : ∀ s, G.b s = u s.1 (s.2.val + 1)
  base : Segment n → Boundary
  touch₁ : ∀ s, base s ∈ cell v (G.i s)
  touch₂ : ∀ s, base s ∈ cell v (G.j s)
  triangle : ∀ s, Facet.Triangle (G.i s) (G.j s) (g.w s.1) (base s) (G.y s) (G.region s)

namespace Polygonal
variable [NeZero k] (P : Polygonal g label v)

def chain : Chain g label P.n P.G.incidence where
  u := P.u
  node e j := along (label (g.src e)) (label (g.dst e)) (P.u e j)
  first := P.first
  last e := by
    by_cases h : P.n e = 0
    · rw [h, P.first]
      exact zero_le_one
    · exact (P.last e h).le
  step e j hj := by
    let s : Segment P.n := ⟨e,⟨j,hj⟩⟩
    have h := (P.G.lt s).le
    rw [P.lo, P.hi] at h
    exact h
  start e := by rw [P.first, along_zero]; rfl
  stop e h := by rw [P.last e h, along_one]; rfl
  seam := P.seam
  left e j := by
    let s : Segment P.n := ⟨e,j⟩
    change along (P.G.i s) (P.G.j s) (P.G.a s) = _
    rw [P.lo, P.src, P.dst]
  right e j := by
    let s : Segment P.n := ⟨e,j⟩
    change along (P.G.i s) (P.G.j s) (P.G.b s) = _
    rw [P.hi, P.src, P.dst]

theorem cone_mass (s : Segment P.n) :
    g.w s.1 * |P.G.incidence.jump s| ≤
      8 * P.chain.fraction s * μ.real (P.G.incidence.region s) := by
  have h := P.G.jump s (P.touch₁ s) (P.touch₂ s)
  rw [P.lo s, P.hi s] at h
  exact (P.triangle s).bound (g.positive s.1) (P.chain.fraction_nonneg s) h

def subdivision : Subdivision g label P.G.incidence :=
  P.chain.assemble P.cone_mass

include P in
theorem stable (ht : NoTies v) :
    g.energy (difference v label) ≤
      2 * ∑ i, difference v label i * residual v (label i) :=
  P.subdivision.stable ht

end Polygonal
end K3.Cone

