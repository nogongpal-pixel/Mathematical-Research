import LadderBox.Expansion
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Cubic truncation of the integrated correction terms

The coefficients below are expressed in derivatives of the indicated
integrals. Further reduction to the scalar boundary tables is separate.
-/

noncomputable section
namespace LadderBox.OrderedGaps
open Finset Filter Asymptotics MeasureTheory
open scoped Topology

variable {F : ℂ → ℂ}

theorem analytic_slope_zero (ha : AnalyticAt ℂ F 0) : AnalyticAt ℂ (dslope F 0) 0 :=
  have hn : {z | AnalyticAt ℂ F z} ∈ 𝓝 (0 : ℂ) := ha.eventually_analyticAt
  ((Complex.differentiableOn_dslope hn).mpr (fun _ hz =>
    (show AnalyticAt ℂ F _ from hz).differentiableAt.differentiableWithinAt)).analyticAt hn

theorem mul_slope (f : ℂ → ℂ) (z : ℂ) : z * dslope f 0 z = f z - f 0 := by
  simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope f 0 z

theorem cubic_step (ha : AnalyticAt ℂ F 0) :
    (fun q : ℂ => q^3 * (F q - F 0)) =O[𝓝 0] (fun q => q^4) :=
  ((isBigO_refl (fun q : ℂ => q^3) (𝓝 0)).mul
    ha.differentiableAt.isBigO_sub).congr_right fun q => by rw [sub_zero, ← pow_succ]

theorem singleton_step (ha : AnalyticAt ℂ F 0) (hz : F 0 = 0) :
    (fun q : ℂ => q * F q - (q^2 * deriv F 0 + q^3 * deriv (dslope F 0) 0))
      =O[𝓝 0] (fun q => q^4) :=
  (cubic_step (analytic_slope_zero (analytic_slope_zero ha))).congr_left fun q => by
    rw [dslope_same, mul_sub, pow_succ q 2, mul_assoc, mul_slope,
        dslope_same, mul_sub, pow_succ q 1, pow_one, mul_assoc, mul_slope, hz]
    ring

theorem double_step (ha : AnalyticAt ℂ F 0) (hz : F 0 = 0) :
    (fun q : ℂ => q^2 * F q - q^3 * deriv F 0)
      =O[𝓝 0] (fun q => q^4) :=
  (cubic_step (analytic_slope_zero ha)).congr_left fun q => by
    rw [dslope_same, mul_sub, pow_succ q 2, mul_assoc, mul_slope, hz, sub_zero]

variable {n k p : ℕ} {x : ℝ}

def weightedFace (n k p : ℕ) (x : ℝ) (S : Finset (Gap n)) (q : ℂ) :=
  tilt n k x q * ((∏ j ∈ S, (gapRate n k p j : ℂ)) *
    faceIntegral k p x (sectorShift n k) (gapRate n k p) S q)

def faceJet (n k p : ℕ) (x : ℝ) (S : Finset (Gap n)) (q : ℂ) : ℂ :=
  let f := weightedFace n k p x S
  if S.card = 1 then q^2 * deriv f 0 + q^3 * deriv (dslope f 0) 0
  else if S.card = 2 then q^3 * deriv f 0 else 0

theorem weighted_analytic (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x)
    {S : Finset (Gap n)} (hS : S.Nonempty) :
    AnalyticAt ℂ (weightedFace n k p x S) 0 :=
  (analytic_tilt n k x).mul (analyticAt_const.mul (analytic_faceIntegral hkp hpn hx _ _ hS))

theorem weighted_zero (k p : ℕ) (x : ℝ) {S : Finset (Gap n)} (hS : S.Nonempty) :
    weightedFace n k p x S 0 = 0 := by
  simp [weightedFace, faceIntegral_zero k p x _ _ hS]

theorem weighted_jet (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x)
    {S : Finset (Gap n)} (hS : S.Nonempty) :
    (fun q => q ^ S.card * weightedFace n k p x S q - faceJet n k p x S q)
      =O[𝓝 0] (fun q => q^4) :=
  have ha := weighted_analytic hkp hpn hx hS
  have hz := weighted_zero k p x hS
  if h1 : S.card = 1 then by
    simpa only [faceJet, h1, if_true, pow_one] using singleton_step ha hz
  else if h2 : S.card = 2 then by
    simpa only [faceJet, h2, if_true, show (2 : ℕ) ≠ 1 by decide, if_false] using double_step ha hz
  else
    have hm : 3 ≤ S.card := by have := card_pos.mpr hS; omega
    have h : weightedFace n k p x S =O[𝓝 0] (fun q => q) := by
      simpa only [hz, sub_zero] using ha.differentiableAt.isBigO_sub
    (face_order_four hm h).congr_left fun q => by simp [faceJet, h1, h2]

def sectorJet (n k p : ℕ) (x : ℝ) (q : ℂ) :=
  ∑ S ∈ surfaces n, faceJet n k p x S q

theorem remainder_cubic (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x) :
    (fun q => remainder n k p x q - sectorJet n k p x q)
      =O[𝓝 0] (fun q => q^4) := by
  simp only [remainder, sectorJet, mul_sum, ← sum_sub_distrib]
  exact IsBigO.sum fun S hS => (weighted_jet hkp hpn hx (surface_nonempty hS)).congr_left
    fun q => by simp only [weightedFace, correction, mul_left_comm, mul_comm, mul_assoc]

theorem sector_cubic_real (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x) :
    (fun q : ℝ => sectorValue n k p x q -
      ((LadderBox.Sector.G n k (Real.log x) q : ℂ) + sectorJet n k p x q))
      =O[𝓝 0] fun q => q^4 :=
  have ht : Tendsto Complex.ofReal (𝓝 0) (𝓝 0) :=
    Complex.ofReal_zero ▸ Complex.continuous_ofReal.tendsto 0
  have hc : (fun q : ℝ => remainder n k p x q - sectorJet n k p x q)
      =O[𝓝 0] fun q => q^4 :=
    IsBigO.of_norm_left <| IsBigO.of_norm_right <| by
      simpa only [Function.comp_def, ← Complex.ofReal_pow, Complex.norm_real] using
        ((remainder_cubic hkp hpn hx).comp_tendsto ht).norm_left.norm_right
  hc.congr' ((sectorBulk_eq_G_near (hkp.trans hpn) (Real.log x)).mono fun q hq =>
    by simp only [sectorValue, hq, add_sub_add_left_eq_sub]) EventuallyEq.rfl

def meanJet (n : ℕ) (x : ℝ) (q : ℂ) :=
  ∑ k ∈ range (n + 1), ∑ p ∈ range (n + 1),
    (((n.choose k : ℝ) * n.choose p / 4^n : ℝ) : ℂ) *
      sectorJet n (min k p) (max k p) x q

open LadderBox.Sector in
theorem normalized_minus_jet (n : ℕ) (hx : 0 < x) :
    (fun q : ℝ => normalized n x q -
      ((average n (fun k p => G n (min k p) (Real.log x) q) : ℂ) + meanJet n x q))
      =O[𝓝 0] fun q => q^4 := by
  simp only [normalized, LadderBox.Sector.average, meanJet, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_ofNat,
    ← sum_add_distrib, ← sum_sub_distrib, ← mul_add, ← mul_sub]
  exact IsBigO.sum fun _ hk => IsBigO.sum fun _ hp =>
    (sector_cubic_real min_le_max (max_le (Nat.le_of_lt_succ (mem_range.mp hk))
      (Nat.le_of_lt_succ (mem_range.mp hp))) hx).const_mul_left _

open LadderBox.Sector in
def bulkPolynomial (n : ℕ) (L q : ℝ) :=
  1 - q*n*tieMass n*L + q^2*average n (fun k p => G₂ n (min k p) L) +
    q^3*average n (fun k p => G₃ n (min k p) L)

/-- Taylor expansion of the full averaged gap model through cubic order.
Only first and second divided differences on supports of size one or two
remain to be evaluated in meanJet. -/
theorem normalized_cubic (n : ℕ) (hx : 0 < x) :
    (fun q : ℝ => normalized n x q -
      ((bulkPolynomial n (Real.log x) q : ℂ) + meanJet n x q))
      =O[𝓝 0] (fun q => q^4) :=
  have hb : (fun q : ℝ =>
        (LadderBox.Sector.average n (fun k p => LadderBox.Sector.G n (min k p) (Real.log x) q) : ℂ)
        - (bulkPolynomial n (Real.log x) q : ℂ)) =O[𝓝 0] fun q => q^4 :=
    IsBigO.of_norm_left <| by
      simpa only [bulkPolynomial, ← Complex.ofReal_sub, Complex.norm_real] using
        (LadderBox.Sector.average_G_cubic n (Real.log x)).norm_left
  ((normalized_minus_jet n hx).add hb).congr_left fun q => by ring

end LadderBox.OrderedGaps
