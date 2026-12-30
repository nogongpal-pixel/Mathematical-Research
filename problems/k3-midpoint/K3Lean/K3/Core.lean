import K3.Transport

open Posture
noncomputable section
namespace K3

abbrev Ambient := Fin 4 → ℝ
def coord {k : ℕ} (α : Point k) : Ambient := fun i => (α i : ℝ) / (k:ℝ)
def gridMean (k : ℕ) (F : Ambient → ℝ) :=
  (∑ α : Point k, F (coord α)) / (Fintype.card (Point k) : ℝ)
def pairing (x : Ambient) (y : Boundary) : ℝ := 2 * ∑ i, x i * y i

theorem pairing_coord {k : ℕ} (α : Point k) (y : Boundary) :
    pairing (coord α) y = Posture.cost α y / k := by
  simp only [pairing, coord, cost_apply, mul_div_assoc, Finset.sum_div, div_mul_eq_mul_div]

end K3
