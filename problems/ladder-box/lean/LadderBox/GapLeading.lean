import LadderBox.PhysicalSector
import LadderBox.Bessel

/-!
# Leading terms for the unsplit positive sector average

The loop factor Cₙ is restored. We switch back to ε = -q so the
coefficient of ε has the sign in (A.4). This applies to the integral
already expressed in gamma and gap variables.
-/

noncomputable section
namespace LadderBox.OrderedGaps
open Filter Asymptotics
open scoped Topology
variable {x : ℝ}

/-- The gamma and gap integral with the order-2n pole removed. -/
def poleRemoved (n : ℕ) (x ε : ℝ) : ℂ :=
  (besselC n : ℂ) * fullNormalized n x (-ε)

private theorem tendsto_neg_left_zero :
    Tendsto (fun ε : ℝ => -ε) (𝓝[<] 0) (𝓝[>] 0) := by
  simpa only [neg_zero] using (tendsto_neg_nhdsLT (a := (0 : ℝ)))

theorem poleRemoved_continuation (n : ℕ) (hx : 0 < x) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧
      poleRemoved n x =ᶠ[𝓝[<] 0] fun ε => F ε :=
  have ha : AnalyticAt ℂ (fun z : ℂ => normalized n x (-z)) 0 :=
    (show AnalyticAt ℂ (normalized n x) (-(0 : ℂ)) by
      simpa only [neg_zero] using analytic_normalized n hx).comp analyticAt_id.neg
  ⟨fun z => (besselC n : ℂ) * normalized n x (-z), analyticAt_const.mul ha,
    (tendsto_neg_left_zero.eventually (fullNormalized_eq_near n hx)).mono fun ε h => by
      simpa only [poleRemoved, Complex.ofReal_neg] using congrArg ((besselC n : ℂ) * ·) h⟩

theorem poleRemoved_linear (n : ℕ) (hx : 0 < x) :
    (fun ε : ℝ => poleRemoved n x ε -
      ((besselC n + ε*n*besselA n*Real.log x : ℝ) : ℂ))
      =O[𝓝[<] 0] fun ε => ε^2 :=
  have h := ((fullNormalized_linear n hx).comp_tendsto
    tendsto_neg_left_zero).const_mul_left (besselC n : ℂ)
  have he : ∀ ε : ℝ, besselC n * (1 - (-ε)*n*tieMass n*Real.log x) =
      besselC n + ε*n*besselA n*Real.log x :=
    fun ε => by rw [← bessel_CT, tieMass]; ring
  h.congr (fun ε => by
    simp only [poleRemoved, Function.comp_apply, mul_sub, ← Complex.ofReal_mul, he])
    (fun ε => by simp)

/-- Explicit factorial version, for comparison with (A.3) and (A.4). -/
theorem poleRemoved_factorials (n : ℕ) (hx : 0 < x) :
    (fun ε : ℝ => poleRemoved n x ε -
      ((4^n / (n.factorial : ℝ)^2 + ε*n*((2*n).factorial / (n.factorial : ℝ)^4) *
        Real.log x : ℝ) : ℂ)) =O[𝓝[<] 0] fun ε => ε^2 := by
  simpa only [besselC, besselA, two_mul] using poleRemoved_linear n hx

end LadderBox.OrderedGaps
end

