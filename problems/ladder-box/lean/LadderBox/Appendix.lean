import LadderBox.Laurent
import LadderBox.Harmonic
import LadderBox.FormalBessel

/-! # Formulas (A.3)–(A.6) and (20) in the original conventions

N = n+1 is the number of loops. The physical variable is ε and the
Schwinger integral takes q = −ε. The function Hm00 is the real iterated
integral H_{−1,0,0}. The other words are log(1+x) and log x.
-/
noncomputable section
namespace LadderBox
open Filter Asymptotics Sector
open scoped Topology
variable {x : ℝ}

namespace Ordered

/-- The minus sign is due to the change of the regulator at order three. -/
theorem appendix_cubic (n : ℕ) (hx : 0 < x) :
    let N := n+1
    let m := (N:ℝ)
    (-(besselC N * fourthClosed N x)) =
      -besselA n * (2*Double.Hm00 x + 6*zetaNat 2*Real.log (1+x) -
        (2*m^2-2*m-1)/m*zetaNat 2*Real.log x + 2*(2*m^2-1)/m^2*zetaNat 3)
        - m*(m^2-6*m+19)/6*besselC N*zetaNat 3 := by
  dsimp only [fourthClosed]
  rw [cubic_rewrite _ _ _ _ _ _ _ (by positivity), Nat.cast_add, Nat.cast_one,
    besselCU_eq, Double.H_harmonic hx]
  ring

/-- The four coefficients in the appendix, for every positive loop count.
The constants C, a and b here are respectively c_{−2N}, a_N and a_{N−1}. -/
theorem appendix_A3_A6 (n : ℕ) (hx : 0 < x) :
    let N := n+1
    let m := (N:ℝ)
    let C := 4^N / (N.factorial : ℝ)^2
    let a := (2*N).factorial / (N.factorial : ℝ)^4
    let b := (2*n).factorial / (n.factorial : ℝ)^4
    (fun ε : ℝ => ε^(2*N) * box n x (-ε) -
      (C + ε * (m*a*Real.log x) +
       ε^2 * ((m*(m-2)/2*C - (2*m+1)*m*a)*zetaNat 2) +
       ε^3 * (-b*(2*Double.Hm00 x + 6*zetaNat 2*Real.log (1+x) -
          (2*m^2-2*m-1)/m*zetaNat 2*Real.log x + 2*(2*m^2-1)/m^2*zetaNat 3)
         - m*(m^2-6*m+19)/6*C*zetaNat 3)))
      =O[𝓝[<] 0] (fun ε => ε^4) := by
  have ht : Tendsto (fun ε : ℝ => -ε) (𝓝[<] 0) (𝓝[>] 0) := by
    simpa only [neg_zero] using (tendsto_neg_nhdsLT (a := (0 : ℝ)))
  have h := four_coefficients n hx
  unfold cubicEstimate at h
  have hc := appendix_cubic n hx
  simp only [besselA, besselC, ← two_mul] at hc
  refine (h.comp_tendsto ht).congr (fun ε => ?_) (fun ε => by simp only [Function.comp_apply]; ring)
  simp only [Function.comp_apply, (even_two.mul_right (n+1)).neg_pow, throughTwo,
    coefficientTwo, besselC, ← hc, show ((2*(n+1)).factorial : ℝ) /
    ((n+1).factorial : ℝ)^4 = besselA (n+1) by rw [besselA, two_mul],
    ← bessel_CT, tieMass]
  ring

end Ordered

namespace BesselFormal
open PowerSeries

/-- Formula (20) at every power of y, including the constant coefficient. -/
theorem all_loops (N : ℕ) (hx : 0 < x) :
    (fun ε => coeff N (rescale (ε^2 / rGamma ε) (schwingerSeries x ε) - expansion x ε))
      =O[𝓝[<] (0:ℝ)] (fun ε => ε^4) :=
  equation_twenty (fun n => Ordered.four_coefficients n hx) N

end BesselFormal
end LadderBox
end
