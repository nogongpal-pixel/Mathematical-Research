import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Coefficient assembly in Sections 6 and 7. All analytic inputs are explicit
values or parameters. No identification of a parameter with an integral is
made by this module. -/
namespace LadderBox.Assembly

/-- Four averaged contributions after applying the scalar identities of
Section 4. T is the central binomial probability, and U its rescaling. -/
noncomputable def boundary (n T U L H z₂ z₃ : ℝ) : ℝ :=
  let M := n/2
  let P := (n-1)*U
  let D := n*U
  let J := n*(n-1)/4 - P
  let W := n*((n+1)*T-1)/2
  let W₂ := (n+1)*(3*n^2+n-1)*U/(3*n) - n*(n+1)/4
  let F₇ := (3*n^3+13*n^2-4)*U/(3*n) - n*(n+1)/2
  let F₉ := n*(n+1)/4-(3*n-1)*U
  let F₁₂ := n*(n^2-1)/24-(n-1)*(3*n^2-2*n+1)*U/(6*n)
  ((M+3*J)*z₂*L+(3*J-M)*z₃-2*P*L^3/3) +
  ((F₇+2*F₁₂-2*W₂-W)*z₃-J*z₂*L) +
  ((F₉-n)*z₃-2*D*z₂*L) +
  D*(2*z₃-L^3/6-H)

noncomputable def cubicBulk (n U L z₂ z₃ : ℝ) : ℝ :=
  (-2*(5*n-4)*U)*L^3/6 +
  (n^2-(2*n^2+6*n-5)*U)*z₂*L +
  (n^2*(n+3)-2*(6*n^3+2*n^2-6*n+1)*U/n)*z₃/3

noncomputable def orderThree (n U L H z₂ z₃ : ℝ) : ℝ :=
  2*n*U*H - (2*n^2-2*n-1)*U*z₂*L +
  (2*(2*n^2-1)*U/n + n*(n^2-6*n+19)/6)*z₃

set_option maxHeartbeats 2000000 in
theorem assemble_cubic (n T L H z₂ z₃ : ℝ) (hn : n ≠ 0) (hd : 2*n-1 ≠ 0) :
    let U := n^2*T/(2*(2*n-1))
    cubicBulk n U L z₂ z₃ - 2*boundary n T U L H z₂ z₃ =
      orderThree n U L H z₂ z₃ := by
  dsimp only [cubicBulk, boundary, orderThree]
  field_simp
  ring

/-- The quadratic logarithm cancels after folding I(x) + I(1/x). -/
theorem assemble_quadratic (n T L z₂ I : ℝ) :
    (2 * (n*(n+1)/4 - n^2*T/2) + n/2) * z₂ + n*L^2/2 -
    2 * (n/2 * I + n/2 * (2*z₂ + L^2/2 - I) +
      (n/2 + n*((n+1)*T-1)/2)*z₂) =
    (n*(n-2)/2 - (2*n+1)*n*T)*z₂ := by
  ring

/-- Reduction of the X and Y rows including F1, F2, F4, F6.
The free symbols I, V, A, A' stand for I(x), T(x), A(x), A(1/x).
The reciprocal and gamma-score identities have been substituted. -/
theorem reduce_xy (M J P L z₂ z₃ I V A A' : ℝ) :
    let I' := 2*z₂+L^2/2-I
    let V' := V-2*z₂*L-L^3/6
    let B := -z₂*L-z₃-A'
    let B' := z₂*L-z₃-A
    let K := L*I-V-2*B
    let K' := -L*I'-V'-2*B'
    let X := (M-2*P)*L*I+M*(A-K)-2*(J+M)*B-(J+M)*V
    let Y := (-M-2*P)*L*I'-2*J*A'+M*(-B'-K')-(J+M+2*P)*V'
    X+Y+(J+2*P)*V+J*(z₂*L+z₃+V') =
      (M+3*J)*z₂*L + (3*J-M)*z₃ - 2*P*L^3/3 := by
  ring

/-- Cubic coefficient check in (20), after extracting the Bessel coefficients
and dividing by C_n. The sign uses q = -ε. -/
theorem generating_cubic (n T L H z₂ z₃ : ℝ) (hn : n ≠ 0) (hd : 2*n-1 ≠ 0) :
    let U := n^2*T/(2*(2*n-1))
    (-orderThree n U L H z₂ z₃) + (n*z₂/2)*(n*T*L) + 7*n*z₃/3 =
      -(4*n*U*H - z₂*(4*(n-1)*n*U+4*(n-1)*U)*L +
        z₃/3*(n*(n-1)*(n-2)-3*n*(n-1)+6*(4*(n-1)*U+n*T)))/2 := by
  dsimp only [orderThree]
  field_simp
  ring

end LadderBox.Assembly
