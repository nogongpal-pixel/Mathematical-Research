import SwitchRegular
import SwitchPlan

/-!
# Static bounds on the initial weights

H is fixed as k varies. Each edge has normalized weight between
1/(Hk) and H/k; the diagonal loads have slack ≥ 1/(H+1).
The incident mass at a primary differs from one by at most H/k.
-/
namespace QueensGreedy
open QueensGrowth QueensOrient QueensSwitch

variable {k H : Nat} {f : Density k} {c : Int}

structure Balanced (f : Density k) (c : Int) (H : Nat) : Prop where
  lower : ∀ e ∈ edges k, f.D ≤ H*k*f.w e
  upper : ∀ e ∈ edges k, k*f.w e ≤ H*f.D
  slack : ∀ d, (H+1)*load f c d ≤ H*f.D
  primary : ∀ j ∈ indices k,
    k * ((primaryScore (edges k) f.w j : Int) - f.D).natAbs ≤ H*f.D

theorem Balanced.strict (b : Balanced f c H) : Strict f c := by
  intro d
  apply Nat.lt_of_not_ge
  intro h
  have le := Nat.le_trans (Nat.mul_le_mul_left _ h) (b.slack d)
  rw [Nat.succ_mul] at le
  have := f.pos
  omega

theorem regular_plans (hH : 0 < H) : Eventually (fun k =>
    ∃ plan : Plan k, ∀ (f : Density k) (c : Int), Balanced f c H → Regular f c plan H) := by
  obtain ⟨N,go⟩ := eventual_plan (4*(H+1)) (by decide : 0 < 1)
    (by omega : 0 < 8*H) (by decide : 0 < 1) (by decide : 0 < 40)
  refine ⟨N+52,?_⟩
  intro k hk
  obtain ⟨plan,cap,gain,early,_⟩ := go k (by omega)
  rw [Nat.one_mul] at gain early
  refine ⟨plan,fun f c b => ⟨Nat.le_of_eq cap.symm,b.slack,?_,by omega⟩⟩
  intro e he
  have h : 8*H*plan.gain ≤ k := by rw [gain,Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  calc
    _ ≤ 8*plan.gain*(H*k*f.w e) := Nat.mul_le_mul_left _ (b.lower e he)
    _ = (8*H*plan.gain)*k*f.w e := by ac_rfl
    _ ≤ _ := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)

#print axioms regular_plans
end QueensGreedy
