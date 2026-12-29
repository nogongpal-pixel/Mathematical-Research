import SwitchObserve
import SwitchScale
import Sharp

/-! Simultaneous feasibility of the numerical hypotheses in Plan.
For any fixed positive rational gain a/b, positive early-time fraction
u/v and integer loss constant C, take s=k, L=loss k and
T = 16 width(k) L. The lower drift hypothesis is separate. -/
namespace QueensSwitch
open QueensGrowth

variable {a b u v k C : Nat}

private theorem fraction_lower (ha : 0 < a) (hb : 0 < b) (large : 2*b ≤ k) :
    k ≤ 2*b*(a*k/b) := by
  have h := Nat.le_mul_of_pos_left k ha
  have z := Nat.lt_div_mul_self hb (show b ≤ a*k by omega)
  rw [Nat.mul_assoc,Nat.mul_comm b]
  omega

private theorem steps_lower (hv : 0 < v) (k : Nat) : k ≤ 2*v*steps k := by
  have hw : 2 ≤ width k * width k := by
    have p : 2 ≤ width k := by unfold width; omega
    exact Nat.le_trans (by decide) (Nat.mul_le_mul p p)
  have l : 2*loss k ≤ k := by
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hw) (Nat.div_mul_le_self k _)
  have h := step_sum k
  exact Nat.le_trans (show k ≤ 2*steps k by omega)
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hv))

private theorem expense (big : 200*b*v*2^(4*(C+1)) ≤ width k) :
    4*b*v*2^(4*(C+1)) * (18*loss k + 2*(16*width k*loss k)) ≤ k := by
  have atLeast : 1 ≤ width k := by unfold width; omega
  have m : loss k ≤ width k*loss k := Nat.le_mul_of_pos_left _ atLeast
  have price : 18*loss k + 2*(16*width k*loss k) ≤ 50*(width k*loss k) := by
    rw [Nat.mul_assoc 16]
    omega
  calc
    _ ≤ 4*b*v*2^(4*(C+1)) * (50*(width k*loss k)) := Nat.mul_le_mul_left _ price
    _ = (200*b*v*2^(4*(C+1))) * (width k*loss k) := by
      rw [show (200:Nat) = 4*50 by rfl]; ac_rfl
    _ ≤ width k * (width k*loss k) := Nat.mul_le_mul_right _ big
    _ = loss k * (width k*width k) := by ac_rfl
    _ ≤ _ := Nat.div_mul_le_self _ _

private theorem drift_target (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (large : 4*(C+1) ≤ k) (kb : 2*b ≤ k) (kv : 2*v ≤ k)
    (big : 200*b*v*2^(4*(C+1)) ≤ width k) :
    k^(steps k+1)*(18*loss k + 2*(16*width k*loss k)) ≤
      a*k/b * min (steps k) (u*k/v) * (k-C)^steps k := by
  let coef := 2^(4*(C+1))
  let cost := 18*loss k + 2*(16*width k*loss k)
  have minLower : k ≤ 2*v * min (steps k) (u*k/v) := by
    by_cases h : steps k ≤ u*k/v
    · rw [Nat.min_eq_left h]; exact steps_lower hv k
    rw [Nat.min_eq_right (by omega)]
    exact fraction_lower hu hv kv
  have cmp : k*(coef*cost) ≤ (a*k/b) * min (steps k) (u*k/v) := by
    apply Nat.le_of_mul_le_mul_left (c := 4*b*v) _
      (Nat.mul_pos (Nat.mul_pos (by decide) hb) hv)
    calc
      _ = k*(4*b*v*coef*cost) := by ac_rfl
      _ ≤ k*k := Nat.mul_le_mul_left _ (expense big)
      _ ≤ (2*b*(a*k/b)) * (2*v * min (steps k) (u*k/v)) :=
        Nat.mul_le_mul (fraction_lower ha hb kb) minLower
      _ = _ := by rw [show (4:Nat) = 2*2 by rfl]; ac_rfl
  calc
    _ = k^steps k * (k*cost) := by rw [Nat.pow_succ,Nat.mul_assoc]
    _ ≤ (coef * (k-C)^steps k) * (k*cost) :=
      Nat.mul_le_mul_right _ (survival large (Nat.sub_le _ _))
    _ = k*(coef*cost) * (k-C)^steps k := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ cmp

theorem eventual_plan (C : Nat) (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v) :
    Eventually (fun k => ∃ plan : Plan k, plan.C = C ∧ plan.gain = a*k/b ∧
      plan.early = u*k/v ∧ plan.L = loss k ∧ plan.T = 16*width k*loss k ∧ plan.s = k) := by
  let N := 128 + 4*(C+1) + 2*b + 2*v + 200*b*v*2^(4*(C+1))
  refine ⟨2^N,?_⟩
  intro k large
  have kp : 0 < k := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) large
  have high : N ≤ k := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) large
  have hw : N ≤ width k :=
    Nat.le_trans ((Nat.le_log2 (Nat.ne_of_gt kp)).mpr large) (Nat.le_add_right _ _)
  have nw : 200*b*v*2^(4*(C+1)) ≤ width k := Nat.le_trans (Nat.le_add_left _ _) hw
  have base : 2^128 ≤ k :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (show 128 ≤ N by unfold N; omega)) large
  obtain ⟨lt,budget⟩ := loss_budget base
  unfold N at high
  have time : steps k ≤ k*(8*width k) :=
    Nat.le_trans (Nat.sub_le _ _) (Nat.le_mul_of_pos_right _ (by unfold width; omega))
  have size : 2*(8*width k)*loss k ≤ 16*width k*loss k := by
    rw [← Nat.mul_assoc 2]
    exact Nat.le_refl _
  exact ⟨⟨C,u*k/v,a*k/b,loss k,16*width k*loss k,k,kp,by omega,lt,budget,time,size,
    drift_target ha hb hu hv (by omega) (by omega) (by omega) nw⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms eventual_plan
end QueensSwitch
