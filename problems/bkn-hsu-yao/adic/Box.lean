/-
Model ID: GPT-6 (exact ID unavailable)
The compact open integral box in the ambient coordinate space.
-/
import Characters
noncomputable section
namespace BKN.Five

abbrev Idx := Fin 2 × Fin 2
abbrev Space := F × (Idx → F) × (Idx → F) × (Idx → Idx → F) × (Idx → Idx → Idx → F)

/-- The five coordinate blocks, with ordered products for the quadratic block. -/
def project (g : G) : Space :=
  let z := (g.1 : F)
  let A := fun i : Idx => g.2.1 i.1 i.2
  let B := fun j : Idx => g.2.2 j.1 j.2
  (z, (fun i => z * A i), (fun j => z^2 * B j),
    (fun i j => z^2 * A i * B j), (fun i j k => z^2 * A i * A j * B k))

def integralBox : Set Space := Metric.closedBall 0 1

theorem integralBox_compact : IsCompact integralBox :=
  isCompact_closedBall _ _

private lemma openProd {X Y : Type} [MetricSpace X] [Zero X] [MetricSpace Y] [Zero Y]
    (hx : IsOpen (Metric.closedBall (0 : X) 1)) (hy : IsOpen (Metric.closedBall (0 : Y) 1)) :
    IsOpen (Metric.closedBall (0 : X × Y) 1) := by
  change IsOpen (Metric.closedBall ((0 : X), (0 : Y)) 1)
  rw [← closedBall_prod_same]
  exact hx.prod hy

private lemma openPi {X : Type} [MetricSpace X] [Zero X]
    (h : IsOpen (Metric.closedBall (0 : X) 1)) :
    IsOpen (Metric.closedBall (0 : Idx → X) 1) := by
  rw [closedBall_pi _ zero_le_one]
  exact isOpen_set_pi Set.finite_univ fun _ _ => h

theorem integralBox_open : IsOpen integralBox :=
  let h : IsOpen (Metric.closedBall (0 : F) 1) :=
    IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  let p := openPi h
  openProd h (openProd p (openProd p (openProd (openPi p) (openPi (openPi p)))))

theorem integralBox_iff (z : Fˣ) (A B : SL) :
    project (z,A,B) ∈ integralBox ↔
      ‖(z : F)‖ ≤ 1 ∧
      (∀ i : Idx, ‖(z : F) * A i.1 i.2‖ ≤ 1) ∧
      (∀ j : Idx, ‖(z : F)^2 * B j.1 j.2‖ ≤ 1) ∧
      (∀ i j : Idx, ‖(z : F)^2 * A i.1 i.2 * B j.1 j.2‖ ≤ 1) ∧
      (∀ i j k : Idx, ‖(z : F)^2 * A i.1 i.2 * A j.1 j.2 * B k.1 k.2‖ ≤ 1) := by
  simp only [integralBox, Metric.mem_closedBall, dist_zero_right, project, Prod.norm_def,
    max_le_iff, pi_norm_le_iff_of_nonneg zero_le_one]

end BKN.Five
#print axioms BKN.Five.integralBox_compact
#print axioms BKN.Five.integralBox_open
#print axioms BKN.Five.integralBox_iff
