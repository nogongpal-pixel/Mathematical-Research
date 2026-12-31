module

public import MirrorPeriods.TrianglesExtra.Many

/-!
# Unimodular actions on normals and interchange of intercepts
-/

@[expose] public section
noncomputable section
open Multiset
namespace MirrorPeriods.Triangles.ZM

def dualEquiv (e : V ≃+ V) : V ≃+ V where
  toEquiv := normalEquiv e
  map_add' n m := by
    apply height_ext
    intro u
    change height (liftNormal e (n+m)) u =
      height (liftNormal e n + liftNormal e m) u
    rw [lift_height,add_height,add_height,lift_height,lift_height]

def swapXY : V ≃+ V where
  toFun := Prod.swap
  invFun := Prod.swap
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def flipY : V ≃+ V where
  toFun m := (m.1,-m.2)
  invFun m := (m.1,-m.2)
  left_inv _ := by simp
  right_inv _ := by simp
  map_add' _ _ := by simp [add_comm]

variable {n m u v : V} {f g h : LP} {a b k l x y : ℕ} {L R : Multiset ℕ} {c p : ℤ}
variable {A B D : Tags}

theorem double_dual (e : V ≃+ V) : normalEquiv (dualEquiv e) = e.toEquiv := by
  apply Equiv.ext
  intro n
  apply height_ext
  intro u
  change height (liftNormal (dualEquiv e) n) u = height (e n) u
  rw [lift_height,height_comm _ n]
  change height (liftNormal e.symm u) n = _
  rw [lift_height,AddEquiv.symm_symm,height_comm]

theorem Orbit.linear (h : Orbit A) (e : V ≃+ V) : Orbit (relabel e.toEquiv A) := by
  simpa only [double_dual] using h.change (dualEquiv e)

theorem orbit_linear (e : V ≃+ V) (A : Tags) : Orbit (relabel e.toEquiv A) ↔ Orbit A := by
  refine ⟨?_,fun h => h.linear e⟩
  intro h
  have hh := h.linear e.symm
  have he : relabel e.symm.toEquiv (relabel e.toEquiv A) = A := by
    apply Finsupp.ext
    intro m
    simpa only [AddEquiv.toEquiv_eq_coe,EquivLike.coe_coe,AddEquiv.symm_apply_apply] using
      (relabel_apply e.symm.toEquiv (relabel e.toEquiv A) (e.toEquiv m)).trans (relabel_apply _ _ _)
  rwa [he] at hh

@[simp] theorem swap_normals (m : V) : swapXY.toEquiv m = (m.2,m.1) := by
  rfl

@[simp] theorem flip_normals (m : V) : flipY.toEquiv m = (m.1,-m.2) := by
  rfl

theorem swap_triangle (a b : ℕ) (L R : Multiset ℕ) :
    relabel swapXY.toEquiv (triangleTags a b L R) = triangleTags b a R L := by
  simp only [triangleTags,_root_.map_add,relabel_flag,relabel_dot,swap_normals]
  rw [add_comm (flag _ L)]
  rfl

theorem Realized.symm (h : Realized a b L R) (s : Sides a b) : Realized b a R L := by
  obtain ⟨_,hd⟩ := h.data s
  rw [← orbit_triangle s.symm hd.right hd.left,← swap_triangle,orbit_linear]
  exact (orbit_triangle s hd.left hd.right).mpr h

theorem swap_realized (s : Sides a b) : Realized a b L R ↔ Realized b a R L := by
  exact ⟨fun h => h.symm s,fun h => h.symm s.symm⟩

theorem unimodular_columns (h : det n m = 1) :
    ∃ e : V ≃+ V, e ex = n ∧ e ey = m := by
  let g := fun u : V => u.1 • n + u.2 • m
  let k := fun v : V => (det v m,det n v)
  have hi : Function.LeftInverse k g := by
    intro u
    simp only [k,g,add_det,smul_det,det_add,det_smul,h,det_self,mul_one,mul_zero,zero_add,add_zero]
  have hj : Function.RightInverse k g := by
    intro u
    unfold k g
    unfold det at h
    ext
    all_goals simp only [det,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_add,Prod.snd_add]
    · linear_combination u.1*h
    linear_combination u.2*h
  have ha : ∀ u v, g (u+v) = g u + g v := by
    intro u v
    simp only [g,Prod.fst_add,Prod.snd_add,add_smul,add_add_add_comm]
  let e : V ≃+ V := ⟨⟨g,k,hi,hj⟩,ha⟩
  refine ⟨e,?_,?_⟩
  · change g ex = n; simp [g,ex]
  change g ey = m
  simp [g,ey]

theorem unit_orbit : Orbit (triangleTags 1 1 {1} {1}) := by
  let D := dot ey 1 + dot (hyp 1 1) 1
  have hD : Away ex D := (away_dot (n := ex) (m := ey) (by decide) 1).add
    (away_dot (n := ex) (m := hyp 1 1) (by decide) 1)
  have hw : spread ex D = (1:ℤ)+0 := by simp [D,det,ex,ey,hyp]
  have h := turn_single (x := 1) (y := 0) prim_ex hD (by decide) hw
  have he : bend ex 1 ey = -(hyp 1 1) := by rw [bend_formula]; decide
  have he' : bend ex 1 (hyp 1 1) = hyp 1 1 := by rw [bend_formula]; decide
  simp only [D,dot_zero,zero_add,_root_.map_add,relabel_dot,fan_apply,he,he'] at h
  have hs : Sides 1 1 := ⟨one_pos,one_pos,by decide⟩
  have hh := h.mpr (by rw [add_comm]; exact Orbit.segment hs.hyp)
  simpa only [triangleTags,dot_pos _ one_pos,add_assoc] using hh

theorem Orbit.unimodular (h : det n m = 1) : Orbit (dot n 1 + dot m 1 + dot (-(n+m)) 1) := by
  obtain ⟨e,he,he'⟩ := unimodular_columns h
  have hh := unit_orbit.linear e
  rw [triangleTags,show hyp 1 1 = -(ex+ey) by decide] at hh
  simp only [_root_.map_add,relabel_flag,relabel_dot,AddEquiv.toEquiv_eq_coe,EquivLike.coe_coe,
    he,he',map_neg] at hh
  simpa only [dot_pos _ one_pos] using hh

end MirrorPeriods.Triangles.ZM
