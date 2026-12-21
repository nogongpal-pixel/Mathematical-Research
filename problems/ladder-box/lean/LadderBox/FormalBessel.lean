import LadderBox.GeneratingFunction
import Mathlib.RingTheory.PowerSeries.Derivative

/-! # Equation (20) in the formal power-series ring with variable y

The powers of v in each Bessel term make every exponent of y integral.
We retain the order-wise asymptotic statement in the regulator ε. -/
noncomputable section
namespace LadderBox.BesselFormal
open PowerSeries Filter Asymptotics
open scoped Topology
open Sector

/-- The series v^j I_j(v), where v = 2√y. -/
def I (j : ℕ) : PowerSeries ℝ :=
  C (2^j) * (X^j * mk (besselTerm j))

/-- The series v^j J_j = v^j I_j(2v). -/
def J (j : ℕ) : PowerSeries ℝ :=
  C (4^j) * (X^j * rescale 4 (mk (besselTerm j)))

theorem coeff_I_mul (a b N : ℕ) :
    coeff N (I a * I b) = scaledProduct a b N := by
  have he : I a * I b = C ((2:ℝ)^(a+b)) *
      (X^(a+b) * (mk (besselTerm a) * mk (besselTerm b))) := by
    rw [pow_add, pow_add, map_mul]
    unfold I
    ac_rfl
  rw [he, coeff_C_mul, coeff_X_pow_mul', scaledProduct]
  split
  · simp only [coeff_mul, coeff_mk, besselProduct]
  · rw [mul_zero]

theorem coeff_J (j N : ℕ) : coeff N (J j) = scaledDouble j N := by
  rw [J, coeff_C_mul, coeff_X_pow_mul', scaledDouble]
  split
  · rename_i h
    rw [coeff_rescale, coeff_mk, ← mul_assoc, ← pow_add, Nat.add_sub_of_le h]
  · rw [mul_zero]

/-- Multiplication by v². -/
def v2 (F : PowerSeries ℝ) : PowerSeries ℝ := C 4 * (X * F)

/-- Differentiating v F(v²/4) with respect to v gives F + 2yF'. -/
def dv (F : PowerSeries ℝ) : PowerSeries ℝ :=
  F + C 2 * (X * PowerSeries.derivative ℝ F)

theorem coeff_v2 (a b N : ℕ) :
    coeff N (v2 (I a * I b)) = vSquared (scaledProduct a b) N := by
  cases N with
  | zero => simp only [v2, coeff_C_mul, coeff_zero_X_mul, mul_zero, vSquared]
  | succ m => rw [v2, coeff_C_mul, coeff_succ_X_mul, coeff_I_mul, vSquared]

theorem coeff_dv (N : ℕ) :
    coeff N (dv (I 0 * I 1)) = besselDerivative N := by
  rw [dv, map_add, coeff_C_mul, coeff_I_mul, bessel_I01, bessel_derivative]
  cases N with
  | zero => simp
  | succ m =>
    rw [coeff_succ_X_mul, coeff_derivative, coeff_I_mul, bessel_I01]
    push_cast
    ring

/-- The full right side of (20), truncated at degree three in ε. -/
def expansion (x ε : ℝ) : PowerSeries ℝ :=
  J 0 + C (ε * Real.log x) * (I 0 * I 1) +
    C (ε^2 * zetaNat 2 / 2) * (J 2 - C 2 * dv (I 0 * I 1)) -
    C (ε^3 / 2) * (C (Double.H x) * v2 (I 0 * I 0) -
      C (zetaNat 2 * Real.log x) * (v2 (I 0 * I 1) + I 1 * I 1) +
      C (zetaNat 3 / 3) * (J 3 - C 3 * J 2 + C 6 * (I 1 * I 1 + I 0 * I 1)))

theorem coeff_expansion (N : ℕ) (x ε : ℝ) :
    coeff N (expansion x ε) = besselSeries N x ε := by
  simp only [expansion, map_add, map_sub, coeff_C_mul, coeff_J, coeff_I_mul,
    coeff_v2, coeff_dv, besselSeries, besselLinear, besselQuadratic, besselCubic]
  ring

/-- The formal series of the rescaled Schwinger integrals. -/
def integralSeries (x ε : ℝ) : PowerSeries ℝ := mk (Ordered.yCoefficient x ε)

/-- The unscaled sum in variable g, with the empty ladder assigned 1. -/
def schwingerSeries (x ε : ℝ) : PowerSeries ℝ :=
  mk (fun N => match N with
    | 0 => 1
    | n+1 => Ordered.box n x (-ε))

/-- Formal substitution of g = y ε² / rΓ into the integral series. -/
theorem integralSeries_eq (x ε : ℝ) :
    integralSeries x ε = rescale (ε^2 / rGamma ε) (schwingerSeries x ε) := by
  apply PowerSeries.ext
  intro N
  rw [integralSeries, schwingerSeries, coeff_rescale, coeff_mk, coeff_mk]
  cases N with
  | zero => simp [Ordered.yCoefficient]
  | succ n => simpa only [one_mul, one_pow] using (Ordered.yCoefficient_scale n x ε 1).symm

/-- Equation (20), interpreted coefficientwise. -/
theorem generating_series {x : ℝ}
    (hc : ∀ n, Ordered.cubicEstimate n x (Ordered.fourthClosed (n+1) x)) (N : ℕ) :
    (fun ε => coeff N (integralSeries x ε - expansion x ε))
      =O[𝓝[<] (0:ℝ)] (fun ε => ε^4) :=
  (Ordered.generating_function hc N).congr_left fun ε => by
    rw [map_sub, coeff_expansion, integralSeries, coeff_mk]

/-- The same statement with the substitution on the integral side shown. -/
theorem equation_twenty {x : ℝ}
    (hc : ∀ n, Ordered.cubicEstimate n x (Ordered.fourthClosed (n+1) x)) (N : ℕ) :
    (fun ε => coeff N (rescale (ε^2 / rGamma ε) (schwingerSeries x ε) - expansion x ε))
      =O[𝓝[<] (0:ℝ)] (fun ε => ε^4) :=
  (generating_series hc N).congr_left fun ε => by rw [integralSeries_eq]

end LadderBox.BesselFormal
end
