import LadderBox.Fourth
import LadderBox.Bessel
import LadderBox.Gamma

/-! # The coefficientwise Bessel generating function of Section 7

The coefficient of y^N in the right side of (20) is specified by finite
Bessel convolutions. Here y = g rΓ / ε² and v = 2√y. No summability in
the loop order is assumed. -/

noncomputable section
namespace LadderBox
open Filter Asymptotics
open scoped Topology
open Sector

/-- Multiplication by v² = 4y shifts the coefficient index by one. -/
def vSquared (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m+1 => 4 * f m

def besselLinear (N : ℕ) (x : ℝ) :=
  scaledProduct 0 1 N * Real.log x

def besselQuadratic (N : ℕ) :=
  zetaNat 2 / 2 * (scaledDouble 2 N - 2 * besselDerivative N)

def besselCubic (N : ℕ) (x : ℝ) :=
  -(vSquared (scaledProduct 0 0) N * Double.H x -
    zetaNat 2 * (vSquared (scaledProduct 0 1) N + scaledProduct 1 1 N) * Real.log x +
    zetaNat 3 / 3 * (scaledDouble 3 N - 3 * scaledDouble 2 N +
      6 * (scaledProduct 1 1 N + scaledProduct 0 1 N))) / 2

/-- The y^N coefficient of the four displayed terms in (20). -/
def besselSeries (N : ℕ) (x ε : ℝ) :=
  scaledDouble 0 N + ε * besselLinear N x + ε^2 * besselQuadratic N + ε^3 * besselCubic N x

theorem besselSeries_zero (x ε : ℝ) : besselSeries 0 x ε = 1 := by
  simp [besselSeries, besselLinear, besselQuadratic, besselCubic, bessel_J,
    bessel_derivative, besselC, scaledProduct, vSquared]

theorem besselLinear_eq (N : ℕ) (x : ℝ) :
    besselLinear N x = besselC N * (N * tieMass N * Real.log x) := by
  rw [besselLinear, bessel_I01, ← bessel_CT, tieMass]
  ring

theorem besselQuadratic_eq (N : ℕ) :
    besselQuadratic N = besselC N * (Ordered.coefficientTwo N + N * zetaNat 2 / 2) := by
  rw [besselQuadratic, ← bessel_quadratic, Ordered.coefficientTwo, ← bessel_CT, tieMass]
  ring

theorem besselCU_eq (m : ℕ) :
    besselC (m+1) * ((m:ℝ)+1) * Rates.U (m+1) = besselA m := by
  rw [Rates.U, ← bessel_CnU, tieMass, Nat.cast_add, Nat.cast_one,
    show 2*((m:ℝ)+1)-1 = 2*m+1 by ring]
  ring

theorem cubic_rewrite (C U n L H z₂ z₃ : ℝ) (hn : n ≠ 0) :
    C * Assembly.orderThree n U L H z₂ z₃ =
      C*n*U * (2*H - (2*n^2-2*n-1)/n*z₂*L + 2*(2*n^2-1)/n^2*z₃) +
      C*n*(n^2-6*n+19)/6*z₃ := by
  unfold Assembly.orderThree
  field_simp
  ring

theorem besselCubic_eq (m : ℕ) (x : ℝ) :
    let N := m+1
    besselCubic N x = besselC N *
      (-Ordered.fourthClosed N x + (N*zetaNat 2/2)*(N*tieMass N*Real.log x) +
        7*N*zetaNat 3/3) := by
  dsimp only [besselCubic, vSquared, Ordered.fourthClosed]
  rw [← bessel_cubic m (Double.H x) (Real.log x) (zetaNat 2) (zetaNat 3)]
  have hr := cubic_rewrite (besselC (m+1)) (Rates.U (m+1)) ((m:ℝ)+1) (Real.log x)
    (Double.H x) (zetaNat 2) (zetaNat 3) (by positivity)
  rw [besselCU_eq] at hr
  rw [Nat.cast_add, Nat.cast_one, ← hr, ← bessel_CT (m+1), tieMass]
  ring

private theorem gamma_transform {F R : ℝ → ℝ} (c b d h r s : ℝ)
    (hF : (fun ε => F ε - c*(1 + ε*b + ε^2*d - ε^3*h))
      =O[𝓝[<] (0:ℝ)] (fun ε => ε^4))
    (hR : (fun ε => R ε - (1 + r*ε^2 + s*ε^3))
      =O[𝓝[<] (0:ℝ)] (fun ε => ε^4)) :
    (fun ε => R ε * F ε -
        (c + ε*(c*b) + ε^2*(c*(d+r)) + ε^3*(c*(-h + r*b + s))))
      =O[𝓝[<] (0:ℝ)] (fun ε => ε^4) := by
  let P (ε : ℝ) := c*(1 + ε*b + ε^2*d - ε^3*h)
  let Q (ε : ℝ) := 1 + r*ε^2 + s*ε^3
  let W (ε : ℝ) := c*((r*d+s*b)+ε*(s*d-r*h)-ε^2*s*h)
  have hP := (show Continuous P by unfold P; fun_prop).continuousWithinAt
    (s := Set.Iio 0) (x := 0)
  have hQ := (show Continuous Q by unfold Q; fun_prop).continuousWithinAt
    (s := Set.Iio 0) (x := 0)
  have hW := (show Continuous W by unfold W; fun_prop).continuousWithinAt
    (s := Set.Iio 0) (x := 0)
  have ht : Tendsto (fun ε : ℝ => ε^4) (𝓝[<] 0) (𝓝 0) := by
    simpa using ((continuous_id'.pow 4 : Continuous (fun t : ℝ => t^4)).tendsto
      0).mono_left (nhdsWithin_le_nhds (s := Set.Iio (0:ℝ)))
  have hr : Tendsto R (𝓝[<] 0) (𝓝 1) := by
    simpa only [Q, sub_add_cancel, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      mul_zero, add_zero, zero_add] using (hR.trans_tendsto ht).add hQ.tendsto
  have h₁ : (fun ε => R ε * (F ε - P ε)) =O[𝓝[<] (0:ℝ)] (fun ε => ε^4) := by
    simpa only [P, one_mul] using (hr.isBigO_one ℝ).mul hF
  have h₂ : (fun ε => P ε * (R ε - Q ε)) =O[𝓝[<] (0:ℝ)] (fun ε => ε^4) := by
    simpa only [Q, one_mul] using (hP.tendsto.isBigO_one ℝ).mul hR
  have h₃ : (fun ε => W ε * ε^4) =O[𝓝[<] (0:ℝ)] (fun ε => ε^4) := by
    simpa only [one_mul] using (hW.tendsto.isBigO_one ℝ).mul
      (isBigO_refl (fun ε : ℝ => ε^4) (𝓝[<] 0))
  exact ((h₁.add h₂).add h₃).congr_left fun ε => by dsimp only [P, Q, W]; ring

namespace Ordered
variable {x : ℝ}

/-- The coefficient on the integral side of (20), with B⁽⁰⁾ = 1. -/
def yCoefficient (x ε : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => (rGamma ε)⁻¹ ^ (n+1) * (ε ^ (2*(n+1)) * box n x (-ε))

/-- Substituting g = y ε² / rΓ gives the chosen coefficient without any
division by ε. -/
theorem yCoefficient_scale (n : ℕ) (x ε y : ℝ) :
    (y * ε^2 / rGamma ε)^(n+1) * box n x (-ε) = y^(n+1) * yCoefficient x ε (n+1) := by
  rw [yCoefficient, div_eq_mul_inv, mul_pow, mul_pow, pow_mul]
  ring

/-- On a punctured interval the normalizing substitution can also be
made in the direction used to define y in the generating function. -/
theorem yCoefficient_recover (n : ℕ) (x g : ℝ) {ε : ℝ} (he : ε ≠ 0)
    (hl : -1 < ε) (hu : ε < 1/2) :
    (g * rGamma ε / ε^2)^(n+1) * yCoefficient x ε (n+1) =
      g^(n+1) * box n x (-ε) := by
  have hr : 0 < rGamma ε :=
    div_pos (mul_pos (mul_pos (Real.exp_pos _) (Real.Gamma_pos_of_pos (by linarith)))
      (pow_pos (Real.Gamma_pos_of_pos (by linarith)) _))
      (Real.Gamma_pos_of_pos (by linarith))
  rw [← yCoefficient_scale, div_mul_cancel₀ _ (pow_ne_zero 2 he), mul_div_cancel_right₀ _ hr.ne']

theorem yCoefficient_zero (x ε : ℝ) :
    yCoefficient x ε 0 = besselSeries 0 x ε := (besselSeries_zero x ε).symm

/-- Transport any fourth-order remainder. A change of the cubic
coefficient has opposite sign in the ε variable. -/
theorem generating_transfer (n : ℕ) {c : ℝ} (hc : cubicEstimate n x c) :
    (fun ε => yCoefficient x ε (n+1) - (besselSeries (n+1) x ε +
      ε^3 * besselC (n+1) * (fourthClosed (n+1) x - c)))
      =O[𝓝[<] (0:ℝ)] (fun ε => ε^4) := by
  let N := n+1
  have ht : Tendsto (fun ε : ℝ => -ε) (𝓝[<] 0) (𝓝[>] 0) := by
    simpa only [neg_zero] using (tendsto_neg_nhdsLT (a := (0 : ℝ)))
  have hi : (fun ε : ℝ => ε^(2*N)*box n x (-ε) -
      besselC N * (1 + ε*(N*tieMass N*Real.log x) + ε^2*coefficientTwo N -
        ε^3*c)) =O[𝓝[<] 0] (fun ε => ε^4) := by
    unfold cubicEstimate at hc
    refine (hc.comp_tendsto ht).congr ?_ ?_
    · intro ε
      simp only [N, Function.comp_def, throughTwo, (even_two.mul_right (n+1)).neg_pow]
      ring
    · intro ε
      simp only [Function.comp_def, (show Even (4:ℕ) by decide).neg_pow]
  have h := gamma_transform (F := fun ε => ε^(2*N)*box n x (-ε))
    (R := fun ε => (rGamma ε)⁻¹ ^ N) (besselC N) (N*tieMass N*Real.log x)
    (coefficientTwo N) c (N*zetaNat 2/2) (7*N*zetaNat 3/3)
    hi ((rGamma_cubic N).mono nhdsWithin_le_nhds)
  refine h.congr_left fun ε => ?_
  rw [yCoefficient, besselSeries, besselLinear_eq, besselQuadratic_eq,
    besselCubic_eq, bessel_J, Nat.descFactorial_zero, Nat.cast_one, one_mul]
  dsimp only [N]
  ring

/-- The unconditional coefficient estimate with real boundary integrals. -/
theorem generating_integral (n : ℕ) (hx : 0 < x) :
    (fun ε => yCoefficient x ε (n+1) - (besselSeries (n+1) x ε +
      ε^3 * besselC (n+1) * (fourthClosed (n+1) x - fourthIntegral (n+1) x)))
      =O[𝓝[<] (0:ℝ)] (fun ε => ε^4) :=
  generating_transfer n (fourth_integral n hx)

/-- Conversion of a real Schwinger expansion to the coefficient of y^(n+1).
Only the cubic estimate for this loop count is used. -/
theorem generating_coefficient (n : ℕ) (hc : cubicEstimate n x (fourthClosed (n+1) x)) :
    (fun ε => yCoefficient x ε (n+1) - besselSeries (n+1) x ε)
      =O[𝓝[<] (0:ℝ)] (fun ε => ε^4) := by
  simpa only [sub_self, mul_zero, add_zero] using generating_transfer n hc

/-- Each positive-loop generating coefficient through order three is
equivalent to the corresponding fourth Laurent coefficient. -/
theorem generating_coefficient_iff (n : ℕ) (hx : 0 < x) :
    ((fun ε => yCoefficient x ε (n+1) - besselSeries (n+1) x ε)
      =O[𝓝[<] (0:ℝ)] (fun ε => ε^4)) ↔ cubicEstimate n x (fourthClosed (n+1) x) := by
  refine ⟨fun hs => ?_, generating_coefficient n⟩
  have ht : Tendsto (fun q : ℝ => -q) (𝓝[>] 0) (𝓝[<] 0) := by
    simpa only [neg_zero] using (tendsto_neg_nhdsGT (a := (0 : ℝ)))
  have h := (hs.sub (generating_integral n hx)).comp_tendsto ht
  have he : (fun q : ℝ => q^3 * besselC (n+1) *
      (fourthIntegral (n+1) x - fourthClosed (n+1) x))
      =O[𝓝[>] 0] (fun q => q^4) := by
    refine h.congr (fun q => ?_) (fun q => ?_)
    · simp only [Function.comp_def]
      ring
    · simp only [Function.comp_def, (show Even (4:ℕ) by decide).neg_pow]
  exact ((fourth_integral n hx).add he).congr_left fun q => by ring

/-- Coefficientwise generating series, including y⁰. -/
theorem generating_function
    (hc : ∀ n, cubicEstimate n x (fourthClosed (n+1) x)) (N : ℕ) :
    (fun ε => yCoefficient x ε N - besselSeries N x ε)
      =O[𝓝[<] (0:ℝ)] (fun ε => ε^4) := by
  cases N with
  | zero =>
    simp only [yCoefficient_zero, sub_self]
    exact isBigO_zero _ _
  | succ n => exact generating_coefficient n (hc n)

end Ordered
end LadderBox
end
