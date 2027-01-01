/-
Model ID: GPT-6 (exact ID unavailable)
Entrywise bounds and the two unipotent matrices in the torus integral.
-/
import Characters
noncomputable section
namespace BKN.Five
open Matrix

def atMost (A : SL) (i : ℕ) : Prop := ∀ r s : Fin 2, ‖A r s‖ ≤ (5:ℝ)^i

def triangular (m : ℤ) (x : F) : SL :=
  ⟨!![(5:F)^m, x * (5:F)^(-m); 0, (5:F)^(-m)], by
    simp only [det_fin_two_of, mul_zero, sub_zero, zpow_neg]
    exact mul_inv_cancel₀ (zpow_ne_zero _ (by norm_num))⟩

lemma triangularBound (m : ℤ) (x : F) (i : ℕ) :
    atMost (triangular m x) i ↔ bounded m x i := by
  simp [atMost, triangular, Fin.forall_fin_two, bounded,
    show (0:ℝ) ≤ 5^i by positivity, and_comm, and_left_comm]

lemma centralNorm (d : ℕ) :
    ‖((uniformizer^d : Fˣ) : F)‖ = ((5:ℝ)^d)⁻¹ := by
  simpa only [zpow_natCast, zpow_neg] using diagonalInt d

lemma scaleBound (h : ℕ) (z x : F) (hz : ‖z‖ = ((5:ℝ)^h)⁻¹) :
    ‖z*x‖ ≤ 1 ↔ ‖x‖ ≤ (5:ℝ)^h :=
  by rw [norm_mul,hz, inv_mul_le_iff₀ (by positivity), mul_one]

lemma squareNorm (d : ℕ) (z : F) (hz : ‖z‖ = ((5:ℝ)^d)⁻¹) :
    ‖z^2‖ = ((5:ℝ)^(2*d))⁻¹ :=
  by rw [norm_pow, hz, inv_pow, Nat.mul_comm 2 d, pow_mul]

lemma productBound (x y : F) (a b : ℕ) (hx : ‖x‖ ≤ (5:ℝ)^a) (hy : ‖y‖ ≤ (5:ℝ)^b) :
    ‖x*y‖ ≤ (5:ℝ)^(a+b) := by
  rw [norm_mul, pow_add]
  exact mul_le_mul hx hy (norm_nonneg _) (by positivity)

lemma increase {d i : ℕ} {x : F} (hx : ‖x‖ ≤ (5:ℝ)^i) (hi : i ≤ d) :
    ‖x‖ ≤ (5:ℝ)^d := hx.trans (pow_le_pow_right₀ (by norm_num) hi)

end BKN.Five
