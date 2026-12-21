import LadderBox.BoundaryIntegral
import LadderBox.RateMoments

/-! # A real-integral formula for the fourth coefficient and uniqueness -/
noncomputable section
namespace LadderBox
open Filter Asymptotics MeasureTheory
open scoped Topology

namespace Double
theorem zetaTwo_eq : zetaTwo = Sector.zetaNat 2 :=
  (scalar_I zero_lt_one).symm.trans Scalar.I_one_zeta

theorem H_formula (x : ℝ) :
    H x = ∫ t in Set.Ioo (0 : ℝ) x, ((Real.log t)^2/2 + 3*Sector.zetaNat 2)/(1+t) := by
  simp only [H, h, zetaTwo_eq, add_comm (3 * Sector.zetaNat 2)]

theorem across_zeta {x : ℝ} (hx : 0 < x) :
    (∫ r in Set.Ioi (0 : ℝ), p r * G (r/x)) =
      2 * Sector.zetaNat 3 - (Real.log x)^3/6 - H x := by
  rw [(average_G hx).2, ← scalar_T zero_lt_one, Scalar.T_one_zeta]
end Double

namespace Ordered
open OrderedGaps
variable {x : ℝ}

def fourthIntegral (N : ℕ) (x : ℝ) : ℝ :=
  gammaThree N x - 2 * meanBoundary N x

/-- The fourth coefficient from (1), with the positive-q sign convention. -/
def fourthClosed (N : ℕ) (x : ℝ) : ℝ :=
  Assembly.orderThree N (Rates.U N) (Real.log x) (Double.H x)
    (LadderBox.Sector.zetaNat 2) (LadderBox.Sector.zetaNat 3)

def boundaryClosed (N : ℕ) (x : ℝ) : ℝ :=
  Assembly.boundary N (tieMass N) (Rates.U N) (Real.log x) (Double.H x)
    (LadderBox.Sector.zetaNat 2) (LadderBox.Sector.zetaNat 3)

/-- The real Schwinger integral with the leading pole removed. -/
def cubicEstimate (n : ℕ) (x c : ℝ) : Prop :=
  let N := n+1
  (fun q : ℝ => q ^ (2*N) * box n x q - besselC N * (throughTwo N x q + q^3*c))
    =O[𝓝[>] 0] (fun q => q^4)

theorem fourth_integral (n : ℕ) (hx : 0 < x) :
    cubicEstimate n x (fourthIntegral (n+1) x) := by
  have h := box_through_three n hx
  simp only [meanThree_integral _ hx] at h
  have h' : (fun q : ℝ => ((q ^ (2*(n+1)) * box n x q -
      besselC (n+1) * (throughTwo (n+1) x q + q^3*fourthIntegral (n+1) x) : ℝ) : ℂ))
      =O[𝓝[>] 0] (fun q => q^4) := h.congr_left fun q => by
    unfold fourthIntegral
    push_cast
    ring
  exact IsBigO.of_norm_left (by simpa only [Complex.norm_real] using h'.norm_left)

theorem coefficient_unique {n : ℕ} {a b : ℝ}
    (ha : cubicEstimate n x a) (hb : cubicEstimate n x b) : a = b := by
  have hu : (fun q : ℝ => q^3 * (besselC (n+1) * (a-b)))
      =O[𝓝[>] 0] (fun q => q^4) := (hb.sub ha).congr_left fun q => by ring
  obtain ⟨C, hC, h⟩ := hu.exists_pos
  by_contra hne
  have hp : 0 < ‖besselC (n+1) * (a-b)‖ :=
    norm_pos_iff.mpr (mul_ne_zero (by unfold besselC; positivity) (sub_ne_zero.mpr hne))
  have ht : ∀ᶠ q : ℝ in 𝓝[>] 0, C*q < ‖besselC (n+1) * (a-b)‖ :=
    ((show ContinuousAt (fun q => C*q) (0:ℝ) by fun_prop).tendsto.eventually_lt_const
      (by simpa using hp)).filter_mono nhdsWithin_le_nhds
  obtain ⟨q, hq, h₁, h₂⟩ := ((show ∀ᶠ q : ℝ in 𝓝[>] 0, 0 < q from self_mem_nhdsWithin).and
    (h.bound.and ht)).exists
  rw [norm_mul, norm_pow, norm_pow, Real.norm_eq_abs q, abs_of_pos hq] at h₁
  exact (not_lt.mpr h₁) (by
    convert mul_lt_mul_of_pos_left h₂ (pow_pos hq 3) using 1
    ring)

/-- Exact remaining identity for (A.6). The left side starts with the
Schwinger integral. The right side involves only one- and two-gap quadratures.
No identity evaluating those quadratures is assumed. -/
theorem fourth_iff_boundary (n : ℕ) (hx : 0 < x) :
    cubicEstimate n x (fourthClosed (n+1) x) ↔
    meanBoundary (n+1) x = boundaryClosed (n+1) x := by
  have h : gammaThree (n+1) x - 2 * boundaryClosed (n+1) x = fourthClosed (n+1) x :=
    LadderBox.Sector.cubic_A6 (Nat.succ_pos n) (Real.log x) (Double.H x)
  have hi := fourth_integral n hx
  constructor
  · intro hc
    have e := coefficient_unique hi hc
    unfold fourthIntegral at e
    linarith
  · intro he
    rw [← h, ← he]
    exact hi

end Ordered
end LadderBox
end
