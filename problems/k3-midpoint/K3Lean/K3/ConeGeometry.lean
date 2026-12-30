import K3.ConeMeasure
import K3.Envelope

/-! Supporting cones for the actual K3 weights. Both potentials are
conjugated over the same target boundary, including off-grid labels. -/
open Posture
noncomputable section
namespace K3.Cone
variable {k : ℕ}

def Ucomp (v : Point k → ℝ) : Boundary → ℝ :=
  Laguerre.envelope (fun a y => pairing (coord a) y) v

def Vcomp (v : Point k → ℝ) (X : Ambient) : ℝ :=
  ⨆ y : Boundary, Ucomp v y - pairing X y

def q (v : Point k → ℝ) (X : Ambient) (y : Boundary) : ℝ :=
  pairing X y + Vcomp v X

def d (v : Point k → ℝ) (X : Ambient) : ℝ :=
  Convergence.V k X - Vcomp v X

theorem Ucomp_le (v : Point k → ℝ) (i : Point k) (y : Boundary) :
    Ucomp v y ≤ pairing (coord i) y + v i :=
  Laguerre.envelope_le (c := fun a z => pairing (coord a) z) i y

theorem Ucomp_cell (v : Point k → ℝ) (i : Point k) (y : Boundary) :
    y ∈ cell v i ↔ Ucomp v y = pairing (coord i) y + v i := by
  constructor
  · intro hy
    refine le_antisymm (Ucomp_le v i y) (le_ciInf fun j => ?_)
    simpa only [pairing_coord] using hy j
  · intro h j
    have u := Ucomp_le v j y
    rw [h, pairing_coord, pairing_coord] at u
    exact u

theorem feasible (v : Point k → ℝ) (X : Ambient) (y : Boundary) :
    Ucomp v y ≤ q v X y := by
  have hU : Continuous (Ucomp v) :=
    Laguerre.continuous_envelope (fun a => Convergence.continuous_pairing (coord a))
  refine sub_le_iff_le_add'.mp ?_
  exact le_ciSup (isCompact_range (hU.sub (Convergence.continuous_pairing X))).bddAbove y

theorem Vcomp_le (v : Point k → ℝ) (i : Point k) : Vcomp v (coord i) ≤ v i :=
  ciSup_le fun y => sub_le_iff_le_add'.mpr (Ucomp_le v i y)

theorem Vcomp_grid {v : Point k → ℝ} {i : Point k} (h : (cell v i).Nonempty) :
    Vcomp v (coord i) = v i := by
  obtain ⟨y,hy⟩ := h
  have e := (Ucomp_cell v i y).mp hy
  exact le_antisymm (Vcomp_le v i) (le_of_add_le_add_left (e.symm.le.trans (feasible v _ y)))

theorem d_grid [NeZero k] {v : Point k → ℝ} {i : Point k} (h : (cell v i).Nonempty) :
    d v (coord i) = weight i - v i := by rw [d, Convergence.V_grid, Vcomp_grid h]

theorem active_zero (v : Point k → ℝ) (y : Boundary) (X : Ambient) :
    Active (q v) (d v) 0 y X ↔ Ucomp v y = q v X y := by
  constructor
  · intro hw
    obtain ⟨i, hi⟩ := Laguerre.exists_eq_envelope
      (c := fun a z => pairing (coord a) z) (v := v) y
    refine le_antisymm (feasible v X y) ?_
    have ha : q v X y ≤ q v (coord i) y := by simpa using hw (coord i)
    exact ha.trans ((add_le_add le_rfl (Vcomp_le v i)).trans_eq hi)
  · intro he Y
    simpa using he.symm.le.trans (feasible v Y y)

theorem active_one [NeZero k] (v : Point k → ℝ) (y : Boundary) (X : Ambient) :
    Active (q v) (d v) 1 y X ↔ Convergence.U k y = pairing X y + Convergence.V k X := by
  have he (Y : Ambient) : q v Y y + 1 * d v Y = pairing Y y + Convergence.V k Y := by
    unfold q d
    ring
  constructor
  · intro hw
    obtain ⟨i, hi⟩ := Convergence.U_attain k y
    refine le_antisymm (Convergence.feasible k X y) ?_
    rw [hi, ← Convergence.V_grid i, ← he, ← he]
    exact hw _
  · intro h Y
    rw [he, he, ← h]
    exact Convergence.feasible k Y y

theorem initial {v : Point k → ℝ} {y : Boundary} {i : Point k} (hy : y ∈ cell v i) :
    Active (q v) (d v) 0 y (coord i) := by
  rw [active_zero, q, Vcomp_grid (show (cell v i).Nonempty from ⟨y,hy⟩)]
  exact (Ucomp_cell v i y).mp hy

theorem terminal [NeZero k] (v : Point k → ℝ) {y : Boundary} {i : Point k}
    (hy : y ∈ cell weight i) : Active (q v) (d v) 1 y (coord i) := by
  rw [active_one, Convergence.V_grid]
  exact Convergence.U_cell i y hy

theorem affine_q (v : Point k → ℝ) {x z y : Boundary} {t : ℝ}
    (h : ∀ i, x i = (1-t)*z i + t*y i) (X : Ambient) :
    q v X x = (1-t) * q v X z + t * q v X y := by
  have hp : pairing X x = (1-t) * pairing X z + t * pairing X y := by
    unfold pairing
    rw [mul_left_comm (1-t) (2:ℝ), mul_left_comm t (2:ℝ), ← mul_add,
      Finset.mul_sum _ _ (1-t), Finset.mul_sum _ _ t, ← Finset.sum_add_distrib]
    refine congrArg (2 * ·) (Finset.sum_congr rfl ?_)
    intro i _
    rw [h i]
    ring
  unfold q
  rw [hp]
  ring

def along (i j : Point k) (u : ℝ) : Ambient :=
  fun a => (1-u)*coord i a + u*coord j a

theorem pairing_along (i j : Point k) (u : ℝ) (y : Boundary) :
    pairing (along i j u) y = (1-u) * pairing (coord i) y + u * pairing (coord j) y := by
  unfold pairing
  rw [mul_left_comm (1-u) (2:ℝ), mul_left_comm u (2:ℝ), ← mul_add,
    Finset.mul_sum _ _ (1-u), Finset.mul_sum _ _ u, ← Finset.sum_add_distrib]
  refine congrArg (2 * ·) (Finset.sum_congr rfl ?_)
  intro a _
  unfold along
  ring

theorem Vcomp_along {v : Point k → ℝ} {i j : Point k} {z : Boundary}
    (hi : z ∈ cell v i) (hj : z ∈ cell v j) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    Vcomp v (along i j u) = (1-u)*v i + u*v j := by
  apply le_antisymm
  · apply ciSup_le
    intro y
    rw [pairing_along]
    linarith only [mul_le_mul_of_nonneg_left (Ucomp_le v i y) (sub_nonneg.mpr hu'),
      mul_le_mul_of_nonneg_left (Ucomp_le v j y) hu]
  · have h := feasible v (along i j u) z
    rw [q, pairing_along] at h
    linarith only [h, congrArg ((1-u) * ·) ((Ucomp_cell v i z).mp hi),
      congrArg (u * ·) ((Ucomp_cell v j z).mp hj)]

theorem base_active {v : Point k → ℝ} {i j : Point k} {z : Boundary}
    (hi : z ∈ cell v i) (hj : z ∈ cell v j) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    Active (q v) (d v) 0 z (along i j u) := by
  rw [active_zero, q, Vcomp_along hi hj hu hu', pairing_along]
  linarith only [congrArg ((1-u) * ·) ((Ucomp_cell v i z).mp hi),
    congrArg (u * ·) ((Ucomp_cell v j z).mp hj)]

/-- The comparison labels of any nontrivial subsegment determine both
original winners even when those labels are virtual. -/
theorem recover_pair {v : Point k → ℝ} {i j : Point k} {z x : Boundary}
    (hi : z ∈ cell v i) (hj : z ∈ cell v j) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hA : Active (q v) (d v) 0 x (along i j a))
    (hB : Active (q v) (d v) 0 x (along i j b)) :
    x ∈ cell v i ∧ x ∈ cell v j := by
  rw [active_zero, q, Vcomp_along hi hj ha (hab.le.trans hb), pairing_along] at hA
  rw [active_zero, q, Vcomp_along hi hj (ha.trans hab.le) hb, pairing_along] at hB
  have hz : pairing (coord i) x + v i = pairing (coord j) x + v j := by
    apply mul_left_cancel₀ (sub_pos.mpr hab).ne'
    linarith only [hA,hB]
  rw [Ucomp_cell, Ucomp_cell]
  constructor <;> linarith only [hA, hz, congrArg (a * ·) hz]

theorem apex_active [NeZero k] (v : Point k → ℝ) {y : Boundary} {X : Ambient}
    (h : ∀ w, Convergence.U k w - pairing X w ≤ Convergence.U k y - pairing X y) :
    Active (q v) (d v) 1 y X := by
  rw [active_one]
  have le : Convergence.V k X ≤ Convergence.U k y - pairing X y := ciSup_le h
  exact le_antisymm (Convergence.feasible k X y) (by linarith only [le])

def projection (i j : Point k) (y : Boundary) :=
  pairing (coord j) y - pairing (coord i) y

theorem recover_projection [NeZero k] {v : Point k → ℝ} {i j : Point k}
    {x y : Boundary} {a b : ℝ} (hab : a < b)
    (hAx : Active (q v) (d v) 1 x (along i j a))
    (hBx : Active (q v) (d v) 1 x (along i j b))
    (hAy : Active (q v) (d v) 1 y (along i j a))
    (hBy : Active (q v) (d v) 1 y (along i j b)) :
    projection i j x = projection i j y := by
  rw [active_one, pairing_along] at hAx hBx hAy hBy
  unfold projection
  apply mul_left_cancel₀ (sub_pos.mpr hab).ne'
  linarith only [hAx,hBx,hAy,hBy]

theorem jump_eq [NeZero k] {v : Point k → ℝ} {i j : Point k}
    {z y : Boundary} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hi : z ∈ cell v i) (hj : z ∈ cell v j)
    (hAy : Active (q v) (d v) 1 y (along i j a))
    (hBy : Active (q v) (d v) 1 y (along i j b)) :
    d v (along i j a) - d v (along i j b) =
      (b-a) * (projection i j y - projection i j z) := by
  have hAz := base_active hi hj ha (hab.le.trans hb)
  have hBz := base_active hi hj (ha.trans hab.le) hb
  rw [active_zero, q, pairing_along] at hAz hBz
  rw [active_one, pairing_along] at hAy hBy
  unfold d projection
  linarith only [hAz, hBz, hAy, hBy]

/-- Primitive data of a family of cones. Separation is required only by
projected slope along the same unordered pair in an overlapping region. -/
structure Geometry (v : Point k → ℝ) (ι : Type) where
  cells : ∀ i, (cell v i).Nonempty
  i : ι → Point k
  j : ι → Point k
  distinct : ∀ e, i e ≠ j e
  a : ι → ℝ
  b : ι → ℝ
  lo : ∀ e, 0 ≤ a e
  lt : ∀ e, a e < b e
  hi : ∀ e, b e ≤ 1
  region : ι → Set Boundary
  measurable : ∀ e, MeasurableSet (region e)
  y : ι → Boundary
  t : Boundary → ι → ℝ
  z : Boundary → ι → Boundary
  inside : ∀ x e, x ∈ region e → 0 < t x e ∧ t x e < 1
  line : ∀ x e, x ∈ region e → ∀ m, x m = (1-t x e)*z x e m + t x e*y e m
  winners : ∀ x e, x ∈ region e → ∀ p, z x e ∈ cell v p ↔ p = i e ∨ p = j e
  support : ∀ e, ∀ u, u = a e ∨ u = b e → ∀ w,
    Convergence.U k w - pairing (along (i e) (j e) u) w ≤
    Convergence.U k (y e) - pairing (along (i e) (j e) u) (y e)
  unique : ∀ x e, x ∈ region e → ∀ f, x ∈ region f →
    ((i f = i e ∧ j f = j e) ∨ (i f = j e ∧ j f = i e)) →
    projection (i f) (j f) (y e) = projection (i f) (j f) (y f) → e = f

@[simp] theorem along_zero (i j : Point k) : along i j 0 = coord i := by
  funext m
  simp [along]

@[simp] theorem along_one (i j : Point k) : along i j 1 = coord j := by
  funext m
  simp [along]

namespace Geometry

variable {v : Point k → ℝ} {ι : Type} [NeZero k] (G : Geometry v ι)

theorem apex (e : ι) :
    Active (q v) (d v) 1 (G.y e) (along (G.i e) (G.j e) (G.a e)) ∧
    Active (q v) (d v) 1 (G.y e) (along (G.i e) (G.j e) (G.b e)) :=
  ⟨apex_active v (G.support e _ (Or.inl rfl)), apex_active v (G.support e _ (Or.inr rfl))⟩

omit [NeZero k] in
theorem base (x : Boundary) (e : ι) (hx : x ∈ G.region e) :
    Active (q v) (d v) 0 (G.z x e) (along (G.i e) (G.j e) (G.a e)) ∧
    Active (q v) (d v) 0 (G.z x e) (along (G.i e) (G.j e) (G.b e)) := by
  have hi := (G.winners x e hx _).mpr (Or.inl rfl)
  have hj := (G.winners x e hx _).mpr (Or.inr rfl)
  exact ⟨base_active hi hj (G.lo e) ((G.lt e).le.trans (G.hi e)),
    base_active hi hj ((G.lo e).trans (G.lt e).le) (G.hi e)⟩

def incidence : Incidence v Ambient ι where
  q := fun _ => q v
  d := d v
  emb := coord
  change i := d_grid (G.cells i)
  initial _ _ h := initial h
  final _ _ h := terminal v h
  A e := along (G.i e) (G.j e) (G.a e)
  B e := along (G.i e) (G.j e) (G.b e)
  region := G.region
  measurable := G.measurable
  t := G.t
  z := G.z
  y _ := G.y
  inside := G.inside
  affine x e h := affine_q v (G.line x e h)
  base := G.base
  apex _ e _ := G.apex e
  separate := by
    intro x e he f hf hA hB kA kB
    have hi := (G.winners x f hf _).mpr (Or.inl rfl)
    have hj := (G.winners x f hf _).mpr (Or.inr rfl)
    have h := recover_pair hi hj (G.lo f) (G.lt f) (G.hi f) hA hB
    refine G.unique x e he f hf ?_
      (recover_projection (G.lt f) kA kB (G.apex f).1 (G.apex f).2)
    rcases (G.winners x e he _).mp h.1 with h₁ | h₁ <;>
      rcases (G.winners x e he _).mp h.2 with h₂ | h₂
    · exact (G.distinct f (h₁.trans h₂.symm)).elim
    · exact Or.inl ⟨h₁,h₂⟩
    · exact Or.inr ⟨h₁,h₂⟩
    · exact (G.distinct f (h₁.trans h₂.symm)).elim

theorem jump (e : ι) {z : Boundary}
    (hi : z ∈ cell v (G.i e)) (hj : z ∈ cell v (G.j e)) :
    G.incidence.jump e = (G.b e - G.a e) *
      (projection (G.i e) (G.j e) (G.y e) - projection (G.i e) (G.j e) z) :=
  jump_eq (G.lo e) (G.lt e) (G.hi e) hi hj (G.apex e).1 (G.apex e).2

end Geometry
end K3.Cone
