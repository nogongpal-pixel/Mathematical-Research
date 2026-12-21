import LadderBox.Main
import LadderBox.ComplexLaurent
import LadderBox.GeneratingFunction

/-! # Analytic remainder in the complex regulator and the Bessel expansion -/
noncomputable section
namespace LadderBox.Ordered
open Filter Asymptotics
open scoped Topology
variable {x : ℝ}

/-- The complex Laurent expansion for q = −ε, with a holomorphic remainder.
The identity is on the side where the defining Schwinger integral converges. -/
theorem ladder_laurent (n : ℕ) (hx : 0 < x) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.re}] 0, z^(2*(n+1)) * complexBox n x z =
        (besselC (n+1) : ℂ) *
          (1 - z * ((n+1 : ℕ) : ℂ) * tieMass (n+1) * Real.log x +
            z^2 * coefficientTwo (n+1) + z^3 * fourthClosed (n+1) x) + z^4 * g z :=
  complex_laurent n hx (four_coefficients n hx)

/-- Section 7, including the constant term in y. This is coefficientwise
in the loop variable and requires no exchange of an infinite series with a limit. -/
theorem ladder_generating_function (N : ℕ) (hx : 0 < x) :
    (fun ε => yCoefficient x ε N - besselSeries N x ε)
      =O[𝓝[<] (0:ℝ)] (fun ε => ε^4) :=
  generating_function (fun n => four_coefficients n hx) N


/-- Equation (1) in the normalization used in the manuscript.
In particular the normalized continuation has value one at zero. -/
theorem equation_one (n : ℕ) (hx : 0 < x) :
    let N := n+1
    let C := (besselC N : ℂ)
    let m := (N:ℝ)
    let U := Rates.U N
    let L := Real.log x
    let Z₂ := Sector.zetaNat 2
    let Z₃ := Sector.zetaNat 3
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.re}] 0, z^(2*N) * complexBox n x z / C =
        1 - z * (N:ℂ) * tieMass N * L +
          z^2 * (((m*(m-2)/2 - (2*m+1)*m*tieMass N)*Z₂ : ℝ) : ℂ) +
          z^3 * ((m*U*(2*Double.H x - (2*m^2-2*m-1)/m*Z₂*L +
            2*(2*m^2-1)/m^2*Z₃) + m*(m^2-6*m+19)/6*Z₃ : ℝ) : ℂ) + z^4*g z := by
  obtain ⟨g,hg,h⟩ := ladder_laurent n hx
  have hC : (besselC (n+1) : ℂ) ≠ 0 := by
    exact_mod_cast (show besselC (n+1) ≠ 0 by unfold besselC; positivity)
  have hm : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
  have hc : fourthClosed (n+1) x =
      let m := ((n+1:ℕ):ℝ)
      m*Rates.U (n+1)*(2*Double.H x -
        (2*m^2-2*m-1)/m*Sector.zetaNat 2*Real.log x +
        2*(2*m^2-1)/m^2*Sector.zetaNat 3) +
        m*(m^2-6*m+19)/6*Sector.zetaNat 3 := by
    dsimp only [fourthClosed, Assembly.orderThree]
    field_simp
    ring
  refine ⟨fun z => g z / (besselC (n+1) : ℂ), hg.div analyticAt_const hC, ?_⟩
  filter_upwards [h] with z hz
  rw [hz, hc, add_div, mul_div_cancel_left₀ _ hC, mul_div_assoc]
  rfl

end LadderBox.Ordered
end
