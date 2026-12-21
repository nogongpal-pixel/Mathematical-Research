import LadderBox.ScaleIntegral
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! Equation (2) with the full prefactor and product Lebesgue measure. -/
noncomputable section
namespace LadderBox.Ordered
open MeasureTheory Finset
open scoped ENNReal
variable {n : ℕ} {x : ℝ}

/-- The positive Schwinger definition with n+1 loops, including the normalization. -/
def box (n : ℕ) (x q : ℝ) : ℝ :=
  Real.exp (-((n:ℝ)+1) * Real.eulerMascheroniConstant * q) * x ^ (1 - ((n:ℝ)+1) * q) *
    ∫ p in positive n, schwinger x q p

/-- The ordered integrand with respect to product Lebesgue measure on
(u,v,t,t₀), with the factors for dt, du/u and dv/v displayed separately. -/
def boxDensity (x q : ℝ) (p : P n) : ℝ :=
  Real.exp (-p.2.2.2 - ∑ i, p.2.2.1 i) * (∏ i, p.2.2.1 i ^ q) *
    ∏ i, ((p.1 i * p.2.1 i / H x p i ^ 2) ^ q * (p.1 i * p.2.1 i)⁻¹)

theorem finalDensity_eq (x q : ℝ) {p : P n} (hp : p ∈ rising n) :
    finalDensity x q p = x⁻¹ * boxDensity x q p := by
  have he (i) : (p.2.2.1 i * p.1 i * p.2.1 i / H x p i ^ 2) ^ q =
      (p.2.2.1 i ^ q) * (p.1 i * p.2.1 i / H x p i ^ 2) ^ q := by
    rw [mul_assoc, mul_div_assoc, Real.mul_rpow (hp.2.2.1 i).le
      (div_nonneg (mul_pos (hp.1.2 i) (hp.2.1.2 i)).le (sq_nonneg _))]
  simp only [finalDensity, boxDensity, he, prod_mul_distrib]
  ac_rfl

/-- Equation (2) for all positive loop counts. The Bochner formula is
accompanied by a transport theorem for the nonnegative integral and integrability. -/
theorem box_ordered (n : ℕ) (hx : 0 < x) (q : ℝ) :
    box n x q =
      Real.exp (-((n:ℝ)+1) * Real.eulerMascheroniConstant * q) *
        x ^ (-((n:ℝ)+1) * q) * ∫ p in rising n, boxDensity x q p := by
  have he : (∫ p in rising n, finalDensity x q p) =
      x⁻¹ * ∫ p in rising n, boxDensity x q p := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun (rising_open n).measurableSet (fun p hp => finalDensity_eq x q hp)
  rw [box, (schwinger_ordered n hx q).integral, he,
    show (1 - ((n:ℝ)+1) * q) = -((n:ℝ)+1) * q + 1 by ring, Real.rpow_add_one hx.ne']
  have hn := hx.ne'
  field_simp

end LadderBox.Ordered
