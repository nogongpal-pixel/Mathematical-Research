module

public import MirrorPeriods.TrianglesExtra.Axes

/-!
# Horizontal insertion, deletion and reversal
-/

@[expose] public section
noncomputable section
open Multiset
namespace MirrorPeriods.Triangles.ZM

def rowRest (a b : ℕ) (L : Multiset ℕ) := flag ex L + dot (hyp a b) 1

variable {n m u v : V} {f g h : LP} {a b k l x y : ℕ} {L R : Multiset ℕ} {c p : ℤ}
variable {A B D : Tags}

theorem Sides.add (s : Sides a b) : Sides a (b+a) := by
  exact ⟨s.left,Nat.add_pos_right _ s.left,Nat.coprime_add_self_right.mpr s.coprime⟩

theorem row_away (ha : 0 < a) (b : ℕ) (L : Multiset ℕ) : Away ey (rowRest a b L) := by
  apply Away.add
  · exact away_flag (by decide) _
  apply away_dot
  simp [det,ey,hyp,ha.ne']

@[simp] theorem spread_rows (a b : ℕ) (L : Multiset ℕ) : spread ey (rowRest a b L) = a := by
  simp [rowRest,det,ey,ex,hyp]

theorem triangle_row (a b : ℕ) (L R : Multiset ℕ) :
    triangleTags a b L R = flag ey R + rowRest a b L := by
  rw [triangleTags,rowRest,add_comm (flag ex L) (flag ey R),add_assoc]

theorem bend_row (a b : ℕ) (p : ℤ) : bend ey p (hyp a b) = (-(a:ℤ),p*a-b) := by
  rw [bend_formula]
  ext <;> simp [det,ey,hyp,sub_eq_add_neg,add_comm]

theorem bend_col (p : ℤ) : bend ey p ex = ex := by
  rw [bend_formula]
  simp [det,ey,ex]

theorem insert_row (ha : 0 < a) (b : ℕ) (L : Multiset ℕ) (hr : largest R ≤ a) :
    Orbit (triangleTags a (b+a) L (a ::ₘ R)) ↔ Orbit (triangleTags a b L R) := by
  have hh := turn_empty (x := a) (y := 0) prim_ey (row_away ha (b+a) L)
    (by omega) (by rw [spread_rows]; omega) hr
  have he : bend ey 1 (hyp a (b+a)) = hyp a b := by
    rw [bend_row]
    ext <;> simp [hyp]
  rw [triangle_row,triangle_row,show a ::ₘ R = attachPart a R by simp [attachPart,ha.ne'],flag_attach,hh]
  simp [rowRest,bend_col,he]

theorem alpha (s : Sides a b) (hl : L.sum = a) (hr : R.sum = b) (hw : largest R ≤ a) :
    Realized a (b+a) L (a ::ₘ R) ↔ Realized a b L R := by
  rw [← orbit_triangle s.add hl (show (a ::ₘ R).sum = b+a by rw [sum_cons,hr,add_comm]),
    ← orbit_triangle s hl hr,insert_row s.left b L hw]

theorem flip_row (ha : 0 < a) (L : Multiset ℕ) (hr : Positive R)
    (hw : largest R ≤ a) (he : b+k = a*R.card) :
    Orbit (triangleTags a b L R) ↔ Orbit (triangleTags a k L (flips a R)) := by
  rw [triangle_row,triangle_row,turn_block prim_ey (row_away ha _ _) ha (spread_rows _ _ _) hr hw]
  have hh : flipY.toEquiv (bend ey R.card (hyp a b)) = hyp a k := by
    rw [flip_normals,bend_row]
    have he' : (b:ℤ)+k = (R.card:ℤ)*a := by rw [mul_comm]; exact_mod_cast he
    ext <;> simp [hyp]
    omega
  rw [← orbit_linear flipY (flag _ _ + relabel _ _)]
  simp only [rowRest,_root_.map_add,relabel_flag,relabel_dot,fan_apply,bend_col,hh]
  rw [show flipY.toEquiv (-ey) = ey by decide,show flipY.toEquiv ex = ex by decide]

theorem beta (s : Sides a b) (t : Sides a k) (hl : L.sum = a) (hr : R.sum = b)
    (hp : Positive R) (hw : largest R ≤ a) (he : b+k = a*R.card) :
    Realized a b L R ↔ Realized a k L (flips a R) := by
  have hh := flips_sum hw
  rw [← orbit_triangle s hl hr,← orbit_triangle t hl (show (flips a R).sum = k by omega)]
  exact flip_row s.left L hp hw he

theorem beta_single (s : Sides a b) (t : Sides a k) (hl : L.sum = a) (he : b+k = a) :
    Realized a b L {b} ↔ Realized a k L {k} := by
  have hk := t.right
  have hb := s.right
  have hw : largest ({b} : Multiset ℕ) < a := by rw [largest_singleton]; omega
  have h := beta s t hl (sum_singleton b) (by simp [Positive,hb]) hw.le (by simp [he])
  simpa only [flips_map hw,map_singleton,show a-b = k by omega] using h

theorem vertical_single (s : Sides a b) (t : Sides k b) (hr : R.sum = b) (he : a+k = b) :
    Realized a b {a} R ↔ Realized k b {k} R := by
  rw [swap_realized s,swap_realized t,beta_single s.symm t.symm hr he]

theorem sides_one (ha : 0 < a) : Sides a 1 := by
  exact ⟨ha,one_pos,Nat.coprime_one_right _⟩

theorem row_one (ha : 0 < a) : Realized a 1 (replicate a 1) {1} := by
  let D := dot ey 1 + dot (hyp a 1) 1
  have hD : Away ex D := (away_dot (n := ex) (m := ey) (by decide) 1).add
    (away_dot (n := ex) (m := hyp a 1) (by simp [det,ex,hyp]) 1)
  have hw : spread ex D = (1:ℤ) := by simp [D,det,ex,ey,hyp]
  have h := turn_repeat prim_ex hD one_pos hw a
  have he : bend ex a ey = -(hyp a 1) := by rw [bend_formula]; ext <;> simp [ex,ey,hyp,det]
  have he' : bend ex a (hyp a 1) = hyp a 1 := by rw [bend_formula]; simp [hyp,ex,det]
  simp only [D,_root_.map_add,relabel_dot,fan_apply,he,he'] at h
  have hh := h.mpr (by rw [add_comm]; exact Orbit.segment (sides_one ha).hyp)
  apply (orbit_triangle (sides_one ha) (by simp) (by simp)).mp
  simpa only [triangleTags,dot_pos _ one_pos,add_assoc] using hh

theorem unit_realized : Realized 1 1 {1} {1} := by
  exact (orbit_triangle (sides_one one_pos) (sum_singleton _) (sum_singleton _)).mp unit_orbit

theorem column_one (ha : 0 < a) : Realized 1 a {1} (replicate a 1) := by
  exact (row_one ha).symm (sides_one ha)

end MirrorPeriods.Triangles.ZM
