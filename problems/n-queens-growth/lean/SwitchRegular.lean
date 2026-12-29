import SwitchAbundance
import SwitchLocal
import TrackingGuard

/-! The same executable tracking guard suffices for candidate drift.
Density regularity supplies a uniform label slack and lower edge weight.
No extra monitor for candidate counts is needed. -/

namespace QueensSwitch
open QueensGeometry QueensOrient QueensCompletion QueensWalk QueensChain QueensGreedy
open QueensGrowth (width)

variable {k H : Nat} {c : Int} {f : Density k} {plan : Plan k} {p : List Cell}

structure Regular (f : Density k) (c : Int) (plan : Plan k) (H : Nat) : Prop where
  cap : 4*(H+1) ≤ plan.C
  slack : ∀ d, (H+1)*load f c d ≤ H*f.D
  floor : ∀ e ∈ edges k, 8*plan.gain*f.D ≤ k^2*f.w e
  early : 20*plan.early+26 ≤ k

private theorem hit_to_loss {M S X Y b : Nat} (kp : 0 < k) (mk : k ≤ M) (xp : 0 < X)
    (slack : k*Y ≤ H*X) (hit : HitBound M 1 S b X Y) :
    k*b ≤ (H+1)*S := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos xp (Nat.lt_of_lt_of_le kp mk))
  have a : k*(Y*M+X*1) ≤ (H+1)*(X*M) := by
    rw [Nat.mul_add,Nat.mul_one,Nat.succ_mul,← Nat.mul_assoc k Y,← Nat.mul_assoc H X,
      Nat.mul_comm k X]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ slack) (Nat.mul_le_mul_left _ mk)
  calc
    _ = k*(b*X*M) := by ac_rfl
    _ ≤ k*(S*(Y*M+X*1)) := Nat.mul_le_mul_left _ hit
    _ = S*(k*(Y*M+X*1)) := by ac_rfl
    _ ≤ S*((H+1)*(X*M)) := Nat.mul_le_mul_left _ a
    _ = _ := by ac_rfl

private theorem residual_slack (reg : Regular f c plan H) {i : Nat} (hi : i ≤ k) (d : Int) :
    k*load f c d ≤ H*residual f c i d := by
  have t := Nat.mul_le_mul_left k (reg.slack d)
  rw [Nat.succ_mul,Nat.mul_add,Nat.mul_left_comm k H,Nat.mul_left_comm k H f.D] at t
  have u := Nat.mul_le_mul_left H (Nat.mul_le_mul_right (load f c d) hi)
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left H (Nat.le_max_right 1 _))
  rw [Nat.mul_sub]
  omega

theorem tracked_label (reg : Regular f c plan H) (clear : tracking f c p = false) (d : Int) :
    4*k*labelScore c (moves k c p) (score f c p.length) d ≤ plan.C * Z f c p := by
  let S := moves k c p
  let w := score f c p.length
  by_cases seen : ∃ e ∈ S, Label c e d
  · obtain ⟨e,he,hd⟩ := seen
    have good := (mem_boardMoves.mp he).2.1
    have positive : 0 < Z f c p := Nat.lt_of_lt_of_le (score_pos f c p.length e good)
      (term_le he w)
    have kp := plan.kp
    have wp : 0 < width k := by unfold width; omega
    have bound := (tracking_clear.mp clear).1
    have ip : p.length ≤ k := by
      by_cases le : p.length ≤ k
      · exact le
      have lt := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos wp)
        (show 0 < coefficient f from Nat.mul_pos (Nat.pow_pos kp)
          (Nat.pow_pos (Nat.mul_pos kp f.pos)))) positive) bound
      simp [ceiling,Nat.sub_eq_zero_of_le (Nat.le_of_not_le le)] at lt
    have labels : d = first e ∨ d = second c e := by
      have lt := (mem_edges.mp good).2
      simp only [first,second,Label] at hd ⊢
      omega
    have test := (tracking_clear.mp clear).2 e he
    have hit : HitBound (2*(k*width k^14)) 1 (Z f c p) (labelScore c S w d)
        (residual f c p.length d) (load f c d) := by
      rcases labels with rfl|rfl
      · exact test.2.2.1
      exact test.2.2.2
    have mk : k ≤ 2 * (k*width k^14) :=
      Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos wp)) (Nat.le_mul_of_pos_left _ (by decide))
    rw [Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_left 4 (hit_to_loss kp mk (Nat.le_max_left 1 _)
      (residual_slack reg ip d) hit)) ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ reg.cap
  have zero : labelScore c S w d = 0 := by
    have eq : labelScore c S w d = total S (fun _ => 0) :=
      total_eq fun e he => if_neg (fun h => seen ⟨e,he,h⟩)
    rw [eq,total_const,Nat.mul_zero]
  change 4*k*labelScore c S w d ≤ _
  rw [zero,Nat.mul_zero]
  exact Nat.zero_le _

private theorem tracked_upper (hk : 0 < k) (clear : tracking f c p = false) :
    (k*f.D)^2 * Z f c p ≤ 2*(k*f.D)*common f c p.length := by
  let W := width k ^ 4
  have pos : 0 < W := Nat.pow_pos (by unfold width; omega)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos pos (Nat.pow_pos (n:=2) hk))
  calc
    _ = W*coefficient f * Z f c p := by unfold coefficient; ac_rfl
    _ ≤ ceiling f c (W+1) p.length := (tracking_clear.mp clear).1
    _ ≤ 2*W*(k*f.D)*k^2*common f c p.length :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega))
        (Nat.pow_le_pow_left (Nat.sub_le _ _) _))
    _ = _ := by ac_rfl

theorem tracked_floor (reg : Regular f c plan H) (clear : tracking f c p = false)
    (e : Cell) (he : e ∈ moves k c p) :
    4*plan.gain*Z f c p ≤ k^3*score f c p.length e := by
  have edge := (mem_boardMoves.mp he).2.1
  have kp := plan.kp
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=2) (Nat.mul_pos kp f.pos))
  calc
    _ = 4*plan.gain*((k*f.D)^2 * Z f c p) := by ac_rfl
    _ ≤ 4*plan.gain*(2*(k*f.D)*common f c p.length) :=
      Nat.mul_le_mul_left _ (tracked_upper kp clear)
    _ = (8*plan.gain*f.D)*(k*common f c p.length) := by rw [show (8:Nat)=4*2 by rfl]; ac_rfl
    _ ≤ (k^2*f.w e)*(k*common f c p.length) := Nat.mul_le_mul_right _ (reg.floor _ edge)
    _ = k^3*(den f c p.length e * score f c p.length e) := by
      rw [cleared f c _ edge,Nat.pow_succ k 2]; ac_rfl
    _ ≤ k^3*((k*f.D)^2 * score f c p.length e) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (den_upper f c kp _ _))
    _ = _ := by ac_rfl

theorem local_of_tracking (par : c=0 ∨ c=1) (reg : Regular f c plan H)
    (clear : tracking f c p = false) : Local k c (score f c) plan p :=
  local_of_regular par (tracked_label reg clear) (fun h => by have := reg.early; omega)
    (fun _ => tracked_floor reg clear)

theorem drift_of_tracking (par : c=0 ∨ c=1) (reg : Regular f c plan H)
    (guarded : ∀ p, f.monitor p = false → tracking f c p = false) :
    Drift (law f c).paths (law f c).weight k c plan :=
  drift_of_local (score_pos f c) fun p hp =>
    local_of_tracking par reg (guarded p (monitor_clear hp))

#print axioms drift_of_tracking
end QueensSwitch
