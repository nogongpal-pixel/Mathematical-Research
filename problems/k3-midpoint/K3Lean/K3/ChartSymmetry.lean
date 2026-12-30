import K3.Chart

/-! Tangential reflection fixes the potential and normal slope and
negates the tangential slope. -/
open Posture
noncomputable section
namespace K3.Chart

variable {u s : ℝ}

theorem good_neg (h : good u s) : good u (-s) :=
  ⟨h.1,neg_le_neg h.2.2,neg_le.mp h.2.1⟩

theorem x_neg (h : good u s) :
    x u (-s) = Equiv.swap (0 : Fin 4) 1 • x u s := by
  apply SimplexBoundary.ext
  intro j
  rw [SimplexBoundary.smul_apply,Equiv.swap_inv,x_eq h,x_eq (good_neg h)]
  fin_cases j <;> norm_num [bary,Equiv.swap_apply_def]
  ring

theorem y_neg (h : good u s) :
    y u (-s) = Equiv.swap (0 : Fin 4) 1 • y u s := by
  rw [y,x_neg h,mirror_smul]
  rfl

theorem F_neg (h : good u s) : F u (-s) = F u s := by
  rw [F,F,x_neg h,K3.Localization.limit_smul]

theorem v_neg_s (h : good u s) : v u (-s) = -v u s := by
  rw [v,v,y_neg h]
  simp

theorem a_neg (h : good u s) : a u (-s) = a u s := by
  rw [a,a,v_neg_s h,abs_neg,y_neg h]
  norm_num [Equiv.swap_apply_def]

end K3.Chart
