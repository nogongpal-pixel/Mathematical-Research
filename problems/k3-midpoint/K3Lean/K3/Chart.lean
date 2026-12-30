import K3.Mirror

/-! Coordinates in a neighborhood of the midpoint of a tetrahedral edge.
The boundary parametrization is extended to the full plane by clamping.
All identities and inequalities concerning it use the indicated rectangle. -/
noncomputable section
open Posture Set
namespace K3.Chart
open Convergence K3.Localization

def good (u s : ℝ) : Prop := u ∈ Icc (0:ℝ) (1/8) ∧ s ∈ Icc (-(1/8):ℝ) (1/8)

def Uc (u : ℝ) := min (1/8) (max 0 u)
def Sc (s : ℝ) := min (1/8) (max (-(1/8)) s)

theorem Uc_cont : Continuous Uc := continuous_const.min (continuous_const.max continuous_id)
theorem Sc_cont : Continuous Sc := continuous_const.min (continuous_const.max continuous_id)

theorem clamped (u s : ℝ) : good (Uc u) (Sc s) :=
  ⟨⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩,
    ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩⟩

def bary (u s : ℝ) : Ambient := ![(1-u)/2+s,(1-u)/2-s,u,0]

variable {u s w r : ℝ}

theorem bary_mem (h : good u s) : bary u s ∈ simplexBoundary (Fin 4) := by
  rcases h with ⟨⟨h₁,h₂⟩,h₃,h₄⟩
  refine ⟨⟨fun i => ?_,?_⟩,⟨3,rfl⟩⟩
  · fin_cases i <;> norm_num [bary] <;> linarith
  · norm_num [bary,Fin.sum_univ_four]

def x (u s : ℝ) : Boundary := SimplexBoundary.mk _ (bary_mem (clamped u s))
def y (u s : ℝ) : Boundary := mirror (x u s)
def F (u s : ℝ) := limitPotential (x u s) / 2 + u / 2
def v (u s : ℝ) := y u s 1 - y u s 0
def a (u s : ℝ) := |v u s| + (y u s 3 - y u s 2) / 2

theorem x_eq (h : good u s) : (x u s : Ambient) = bary u s := by
  change bary (Uc u) (Sc s) = _
  simp only [Uc,Sc,max_eq_right h.1.1,min_eq_right h.1.2,max_eq_right h.2.1,min_eq_right h.2.2]

theorem x_cont : Continuous (fun p : ℝ × ℝ => x p.1 p.2) := by
  apply SimplexBoundary.isometry_coe.isEmbedding.continuous_iff.mpr
  change Continuous (fun p : ℝ × ℝ => bary (Uc p.1) (Sc p.2))
  apply continuous_pi
  intro i
  fin_cases i <;> simp [bary,Uc,Sc] <;> fun_prop

theorem y_cont : Continuous (fun p : ℝ × ℝ => y p.1 p.2) :=
  mirror.continuous.comp x_cont

theorem F_cont : Continuous (fun p : ℝ × ℝ => F p.1 p.2) :=
  ((potential_lipschitz.continuous.comp (SimplexBoundary.continuous_coe.comp x_cont)).div_const
    2).add (continuous_fst.div_const 2)

theorem y_coord_cont (i : Fin 4) : Continuous (fun p : ℝ × ℝ => y p.1 p.2 i) :=
  (SimplexBoundary.continuous_apply_coe i).comp y_cont

theorem v_cont : Continuous (fun p : ℝ × ℝ => v p.1 p.2) :=
  (y_coord_cont 1).sub (y_coord_cont 0)

theorem a_cont : Continuous (fun p : ℝ × ℝ => a p.1 p.2) :=
  v_cont.abs.add (((y_coord_cont 3).sub (y_coord_cont 2)).div_const 2)

theorem v_pos (h : good u s) (hs : 0 < s) : 0 < v u s := by
  apply sub_pos.mpr
  apply (mirror_order (x u s) 1 0).mpr
  rw [x_eq h]
  norm_num [bary]
  linarith

theorem v_neg (h : good u s) (hs : s < 0) : v u s < 0 := by
  apply sub_neg.mpr
  apply (mirror_order (x u s) 0 1).mpr
  rw [x_eq h]
  norm_num [bary]
  linarith

theorem v_zero (h : good u 0) : v u 0 = 0 := by
  apply sub_eq_zero.mpr
  apply (mirror_eq (x u 0) 1 0).mpr
  rw [x_eq h]
  simp [bary]

theorem kink (h : good 0 s) : a 0 s = |v 0 s| := by
  have he : y 0 s 3 = y 0 s 2 := (mirror_eq _ 3 2).mpr (by rw [x_eq h]; rfl)
  simp [a,he]

theorem good_zero : good 0 0 := by norm_num [good]

theorem F_zero : F 0 0 = limitWeight/2 := by
  unfold F
  rw [x_eq good_zero,show bary 0 0 = midPoint by simp [bary,midPoint],← identify]
  ring

theorem y_zero_left (h : good u s) (hs : 0 ≤ s) : y u s 0 = 0 := by
  apply (mirror_zero (x u s) 0).mpr
  intro j
  rw [x_eq h]
  fin_cases j <;> norm_num [bary] <;> linarith only [h.1.2,hs]

theorem y_zero_right (h : good u s) (hs : s ≤ 0) : y u s 1 = 0 := by
  apply (mirror_zero (x u s) 1).mpr
  intro j
  rw [x_eq h]
  fin_cases j <;> norm_num [bary] <;> linarith only [h.1.2,hs]

theorem abs_v (h : good u s) : |v u s| = y u s 0 + y u s 1 := by
  rcases le_total 0 s with hs|hs
  · simp [v,y_zero_left h hs,abs_of_nonneg ((y u s).nonneg 1)]
  · simp [v,y_zero_right h hs,abs_of_nonneg ((y u s).nonneg 0)]

theorem a_eq (h : good u s) : a u s = 1/2 + (y u s 0 + y u s 1)/2 - y u s 2 := by
  have hm := (y u s).sum_eq_one
  rw [Fin.sum_univ_four] at hm
  rw [a,abs_v h]
  linarith only [hm]

theorem x_inj (h : good u s) (h' : good w r) (he : x u s = x w r) : (u,s) = (w,r) := by
  have he' := congrArg (fun z : Boundary => (z : Ambient)) he
  change (x u s : Ambient) = (x w r : Ambient) at he'
  rw [x_eq h,x_eq h'] at he'
  have hw : u = w := congrFun he' 2
  have hr : (1-u)/2+s = (1-w)/2+r := congrFun he' 0
  exact Prod.ext hw (by linarith only [hw,hr])

theorem support_gap (h : good u s) (h' : good w r) :
    objective (x w r) (y u s) - objective (x u s) (y u s) =
    2 * (F w r - (F u s + v u s*(r-s) + a u s*(w-u))) := by
  rw [a_eq h]
  unfold objective pairing F v
  rw [x_eq h, x_eq h']
  norm_num [Fin.sum_univ_four,bary]
  ring

/-- Strict supporting plane at every point of the rectangle, including
the midpoint and the edge itself. -/
theorem support (h : good u s) (h' : good w r) (hne : (u,s) ≠ (w,r)) :
    F u s + v u s*(r-s) + a u s*(w-u) < F w r := by
  have hc : (x u s,y u s) ∈ contact := (contact_graph _ _).mpr rfl
  have hlt : objective (x u s) (y u s) < objective (x w r) (y u s) := by
    apply lt_of_le_of_ne (hc _)
    intro he
    have hw : (x w r,y u s) ∈ contact :=
      (K3.Localization.contact_iff _ _).mpr (he.symm.trans
        ((K3.Localization.contact_iff _ _).mp hc))
    exact hne (x_inj h h' (contact_unique (contact_symm hc) (contact_symm hw)))
  linarith only [support_gap h h',hlt]

end K3.Chart
