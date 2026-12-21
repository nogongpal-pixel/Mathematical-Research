import LadderBox.SingleEvaluation
import LadderBox.JetSplit
import LadderBox.CubicAverage
import LadderBox.Outer

/-! # The first three coefficients of the original integral -/
noncomputable section
namespace LadderBox.Ordered

open OrderedGaps Filter Asymptotics
open scoped Topology
variable {x : ℝ}

def coefficientTwo (n : ℕ) :=
  ((n:ℝ)*(n-2)/2 - (2*n+1)*n*tieMass n)*LadderBox.Sector.zetaNat 2

def throughTwo (n : ℕ) (x q : ℝ) :=
  1 - q*n*tieMass n*Real.log x + q^2 * coefficientTwo n

def gammaThree (n : ℕ) (x : ℝ) :=
  LadderBox.Sector.average n (fun k p => LadderBox.Sector.G₃ n (min k p) (Real.log x))

theorem split_expansion (n : ℕ) (hx : 0 < x) (q : ℝ) :
    (bulkPolynomial n (Real.log x) q : ℂ) + meanJet n x q =
      (throughTwo n x q : ℂ) + (q:ℂ)^3 * ((gammaThree n x : ℂ) + meanThree n x) := by
  have hv : coefficientTwo n = LadderBox.Sector.average n
      (fun k p => LadderBox.Sector.G₂ n (min k p) (Real.log x)) -
      2 * LadderBox.Sector.average n (fun k p => singleAnswer n (min k p) (max k p) x) :=
    (LadderBox.Sector.quadratic_A5_split n hx).symm
  rw [mean_split n hx q (fun k p => singleAnswer n k p x)
    (fun _ _ hk hp => sector_second hk hp hx), throughTwo, hv, gammaThree, bulkPolynomial]
  push_cast
  ring

theorem box_through_three (n : ℕ) (hx : 0 < x) :
    let N := n+1
    (fun q : ℝ => ((q ^ (2*N) * box n x q : ℝ) : ℂ) -
      (besselC N : ℂ) * ((throughTwo N x q : ℂ) + (q:ℂ)^3 *
        ((gammaThree N x : ℂ) + meanThree N x))) =O[𝓝[>] 0] (fun q => q^4) :=
  (box_cubic n hx).congr_left fun q => by rw [split_expansion _ hx]

theorem box_quadratic (n : ℕ) (hx : 0 < x) :
    let N := n+1
    (fun q : ℝ => q ^ (2*N) * box n x q - besselC N * throughTwo N x q)
      =O[𝓝[>] 0] (fun q => q^3) := by
  let N := n+1
  have hb : (fun q : ℝ => q^4) =O[𝓝[>] 0] (fun q => q^3) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with q hq
    simp only [norm_pow, one_mul]
    exact pow_le_pow_of_le_one (norm_nonneg q) (mem_ball_zero_iff.mp hq).le (by decide)
  have hq : (fun q : ℝ => (q : ℂ)^3) =O[𝓝[>] 0] (fun q => q^3) :=
    IsBigO.of_bound 1 <| Eventually.of_forall fun q => by simp [norm_pow]
  have he := ((box_through_three n hx).trans hb).add
    (hq.const_mul_left ((besselC N : ℂ) * ((gammaThree N x : ℂ) + meanThree N x)))
  have hr : (fun q : ℝ => ((q ^ (2*N) * box n x q - besselC N * throughTwo N x q : ℝ) : ℂ))
      =O[𝓝[>] 0] (fun q => q^3) :=
    he.congr_left fun q => by simp only [N, Complex.ofReal_sub, Complex.ofReal_mul]; ring
  exact IsBigO.of_norm_left (by simpa only [Complex.norm_real] using hr.norm_left)

/-- (A.3) through (A.5), for all positive loop counts, in the dimensional
variable ε. The remainder is of relative order three. -/
theorem first_three_coefficients (n : ℕ) (hx : 0 < x) :
    let N := n+1
    (fun ε : ℝ => ε ^ (2*N) * box n x (-ε) - (4^N / (N.factorial : ℝ)^2) *
      (1 + ε*N*tieMass N*Real.log x +
        ε^2 * (((N:ℝ)*(N-2)/2 - (2*N+1)*N*tieMass N)*LadderBox.Sector.zetaNat 2)))
      =O[𝓝[<] 0] (fun ε => ε^3) := by
  have ht : Tendsto (fun ε : ℝ => -ε) (𝓝[<] 0) (𝓝[>] 0) := by
    simpa only [neg_zero] using (tendsto_neg_nhdsLT (a := (0 : ℝ)))
  exact IsBigO.of_norm_right <| by
    simpa only [Function.comp_def, (even_two.mul_right (n+1)).neg_pow, besselC, throughTwo,
      coefficientTwo, neg_mul, sub_neg_eq_add, neg_sq, norm_pow, norm_neg]
      using ((box_quadratic n hx).comp_tendsto ht).norm_right

end LadderBox.Ordered
end
