import A3.Space
import A3.Action

namespace A3

set_option maxHeartbeats 1800000

/-- A commutator evaluated by a linear functional. -/
theorem linear_act {α : Type} (i j : Letter)
    (L : (α → ℚ) →ₗ[ℚ] ℚ) (F : Letter → Letter → α → ℚ) :
    L (fun t => act i j (fun a b => F a b t)) =
      act i j (fun a b => L (F a b)) := by
  fin_cases i <;> fin_cases j <;> norm_num [act, br, ← Pi.sub_def, ← Pi.zero_def]

theorem linear_act2 (i j : Letter)
    (L : Arr →ₗ[ℚ] ℚ) (F : Letter → Letter → Arr) :
    L (fun w t => act i j (fun a b => F a b w t)) =
      act i j (fun a b => L (F a b)) := by
  have sub (x y : Arr) : L (fun w t => x w t - y w t) = L x - L y := map_sub L x y
  have zz : L (fun _ _ => 0) = 0 := map_zero L
  fin_cases i <;> fin_cases j <;> norm_num [act, br, sub, zz]

def atWord (y : Word) : SeqQ →ₗ[ℚ] ℚ := LinearMap.proj y
def atPair (w y : Word) : Arr →ₗ[ℚ] ℚ :=
  (atWord y).comp (LinearMap.proj w)

theorem d_act (i j k : Letter) (F : Letter → Letter → SeqQ) (y : Word) :
    D k (fun t => act i j (fun a b => F a b t)) y =
      act i j (fun a b => D k (F a b) y) :=
  linear_act i j ((atWord y).comp (D k)) F

theorem act_neg (i j : Letter) (x : Mat) :
    act i j (fun a b => -x a b) = -act i j x := by
  simpa using act_smul i j (-1) x

theorem commuteZ (z : Letter) (hz : 7 ≤ z) (F : SeqQ) :
    D z (D 4 F) = D 4 (D z F) := by
  funext w
  have h := D_comm z 4 hz (by decide) F w
  have a : z = 7 ∨ z = 8 := (by decide : ∀ z : Fin 9, 7 ≤ z → z = 7 ∨ z = 8) z hz
  rcases a with rfl | rfl <;> exact (sub_eq_zero.mp h).symm

end A3
