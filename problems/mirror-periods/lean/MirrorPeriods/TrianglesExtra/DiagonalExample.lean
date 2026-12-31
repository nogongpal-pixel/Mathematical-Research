module

public import MirrorPeriods.TrianglesExtra.Balance

/-!
# Reversing the extra diagonal example at the optimal threshold
-/

@[expose] public section
noncomputable section
open Multiset
namespace MirrorPeriods.Triangles.ZM

def ray (t : ℕ) : V := (t,1)

variable {t : ℕ}

variable {n m u v : V} {f g h : LP} {a b k l x y : ℕ} {L R : Multiset ℕ} {c p : ℤ}
variable {A B D : Tags}

theorem ray_prim (t : ℕ) : Prim (ray t) := by
  exact ⟨ey,height_ey _⟩

theorem bend_still (h : det n m ≤ 0) (p : ℤ) : bend n p m = m := by
  rw [bend_formula,max_eq_right h,mul_zero,zero_smul,add_zero]

theorem bend_ray (t : ℕ) : bend ex t ey = ray t := by
  rw [bend_formula]
  ext <;> simp [ex,ey,ray,det]

theorem end_ray (hp : 0 < t) (ht : t = k+1) (ha : a = t*t) :
    Orbit (dot (ray t) t + (dot (-ey) 1 + dot (hyp a k) 1)) := by
  have hp' : 0 < (t:ℤ) := by omega
  have hd : det (ray t) (hyp a k) = t := by
    simp only [ray,det,hyp,Prod.fst_neg,Prod.snd_neg]
    rw [ha,ht,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    ring
  have he : det (ray t) (-ey) = -(t:ℤ) := by simp [det,ey,ray]
  have hD := (away_dot (show det (ray t) (-ey) ≠ 0 by omega) 1).add
    (away_dot (show det (ray t) (hyp a k) ≠ 0 by omega) 1)
  have hw : spread (ray t) (dot (-ey) 1 + dot (hyp a k) 1) = (t:ℤ) + 0 := by
    simp only [spread_add,spread_dot,hd,he,max_eq_right (show -(t:ℤ) ≤ 0 by omega),max_eq_left hp'.le]
    simp
  have hm : bend (ray t) 1 (hyp a k) = ey := by
    rw [bend_formula,hd,max_eq_left hp'.le,one_mul]
    ext <;> simp [ray,ey,hyp,ha]
    omega
  rw [turn_single (x := t) (y := 0) (ray_prim t) hD (by omega) hw]
  rw [dot_zero,zero_add,_root_.map_add,relabel_dot,relabel_dot,fan_apply,fan_apply,
    bend_still (show det (ray t) (-ey) ≤ 0 by omega),hm,add_comm]
  exact Orbit.segment prim_ey

theorem before_ray (hk : 1 < k) (ht : t = k+1) (ha : a = t*t) :
    Orbit (flag ex (replicate t t) + (dot ey t + dot (-ey) 1 + dot (hyp a k) 1)) := by
  have hd : det ex (hyp a k) = -(k:ℤ) := by simp [det,ex,hyp]
  have hD := ((away_dot (show det ex ey ≠ 0 by decide) t).add
    (away_dot (show det ex (-ey) ≠ 0 by decide) 1)).add (away_dot (show det ex (hyp a k) ≠ 0 by omega) 1)
  have hw : spread ex (dot ey t + dot (-ey) 1 + dot (hyp a k) 1) = (t:ℤ) := by
    simp [det,ex,ey,hyp]
  rw [turn_repeat prim_ex hD (by omega) hw]
  simp only [_root_.map_add,relabel_dot,fan_apply,bend_ray,bend_still (show det ex (-ey) ≤ 0 by decide),
    bend_still (show det ex (hyp a k) ≤ 0 by omega),add_assoc]
  exact end_ray (by omega) ht ha

theorem diagonal_orbit (hk : 1 < k) (ht : t = k+1) (ha : a = t*t) :
    Orbit (triangleTags a (a+k) (replicate t t) ((a-1) ::ₘ {t})) := by
  have hx : t < a := by nlinarith
  let D := rowRest a (a+k) (replicate t t)
  have hD : Away ey D := row_away (by omega) _ _
  have hw : spread ey D = ((a-1:ℕ):ℤ) + (1:ℕ) := by rw [show D = _ from rfl,spread_rows]; omega
  have h := turn_empty (y := 1) prim_ey hD (by omega) hw (L := {t}) (by rw [largest_singleton]; omega)
  have hh : bend ey 1 (hyp a (a+k)) = hyp a k := by rw [bend_row]; ext <;> simp [hyp]
  rw [triangle_row,show (a-1) ::ₘ {t} = attachPart (a-1) {t} by simp [attachPart,show a-1 ≠ 0 by omega],flag_attach,h]
  simp only [D,rowRest,_root_.map_add,relabel_dot,relabel_flag,fan_apply,bend_col,hh]
  have he := before_ray hk ht ha
  rw [dot_pos ey (show 0 < t by omega)] at he
  convert he using 1
  ac_rfl

theorem diagonal_extra (hk : 1 < k) (ha : a = (k+1)^2) :
    ∃ z : Actual a (a+k), largest z.val.val.1.parts < a ∧ largest z.val.val.2.parts < a := by
  have ht : k+2 ≤ a := by nlinarith
  have hr : a = (k+1)*(k+1) := ha.trans (sq _)
  have hs : Sides a (a+k) := ⟨by omega,by omega,(diagonal_sharp hk ha).1⟩
  have he : a+k = a-1+(k+1) := by omega
  let p := rectangle (Nat.succ_pos _) hr
  let q := putPart (show 0 < a-1 by omega) (onePart (k+1) (Nat.succ_pos k)) he
  have hh : Realized a (a+k) p.parts q.parts :=
    (orbit_triangle hs p.parts_sum q.parts_sum).mp (diagonal_orbit hk rfl hr)
  refine ⟨⟨⟨(p,q),hh.admissible hs (by omega)⟩,hh⟩,?_,?_⟩
  · exact (rect_top (Nat.succ_pos k) hr (Nat.succ_pos k)).trans_lt (by omega)
  change largest ((a-1) ::ₘ {k+1}) < a
  rw [largest_cons,largest_singleton]
  omega

theorem actual_diagonal_sharp (hk : 1 < k) (ha : a = (k+1)^2) :
    a.Coprime (a+k) ∧ Z (a+k) (a+k+k) < Z a (a+k) := by
  classical
  have w := in_range (Nat.zero_lt_of_lt hk) ha.ge
  have h := (diagonal_sharp hk ha).1
  have s : Sides k a := ⟨w.pos,w.a_pos,(Nat.coprime_self_add_right.mp h).symm⟩
  obtain ⟨z,hx,hy⟩ := diagonal_extra hk ha
  have hn : ¬Function.Surjective (actualFaces w s) := by
    intro hs
    exact ((actualFaces_iff w s z).mp (hs z)).elim hx.ne hy.ne
  have he := Fintype.card_lt_of_injective_not_surjective _ (actualFaces_inj w s) hn
  rw [Fintype.card_sum] at he
  have hw := range_large w
  obtain ⟨hc,hf⟩ := actual_step s (by omega) (by omega)
  refine ⟨h,?_⟩
  rw [actual_diag s.add (by omega),hc,hf,ite_eq_right hk.ne',add_zero,card_Zstar s w.lt.ne,
    card_Z s w.lt.ne,card_Z (diagonal_sides s) (by omega)]
  simpa only [Nat.card_eq_fintype_card] using he

end MirrorPeriods.Triangles.ZM
