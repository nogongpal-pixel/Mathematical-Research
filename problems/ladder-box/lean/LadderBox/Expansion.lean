import LadderBox.SectorIntegral
import LadderBox.BulkCubic
import LadderBox.BulkAverage

/-!
# The normalized expansion in integrated gap coordinates

The loops are indexed by n here. The ordered counts k and p obey k ≤ p ≤ n.
The integral in each nonempty summand is over a full product of gamma and
unit-interval coordinates. This file does not assume that the ordered model
has the same value as the original Schwinger integral.
-/

namespace LadderBox.OrderedGaps
noncomputable section
open Finset Filter Asymptotics MeasureTheory
open scoped Topology

variable {n k p : ℕ} {x : ℝ}

def gapRate (n k p : ℕ) (a : Gap n) : ℝ :=
  if a.2.val < (if a.1 then p else k) then (a.2.val : ℝ) + 1
  else (n : ℝ) - a.2.val

theorem gapRate_pos (n k p : ℕ) (a : Gap n) : 0 < gapRate n k p a :=
  iteInduction (fun _ => by positivity) (fun _ => sub_pos.mpr (Nat.cast_lt.mpr a.2.isLt))

def tilt (n k : ℕ) (x : ℝ) (q : ℂ) :=
  Complex.exp (q * (2 * (k : ℂ) - (n : ℂ)) * (Real.log x : ℂ) -
    (n : ℂ) * (Real.eulerMascheroniConstant : ℂ) * q)

def surfaces (n : ℕ) : Finset (Finset (Gap n)) :=
  (univ : Finset (Gap n)).powerset.erase ∅

def remainder (n k p : ℕ) (x : ℝ) (q : ℂ) :=
  tilt n k x q * ∑ S ∈ surfaces n, correction k p x (sectorShift n k) (gapRate n k p) S q

def sectorValue (n k p : ℕ) (x : ℝ) (q : ℂ) :=
  sectorBulk n k (Real.log x) q + remainder n k p x q

def normalized (n : ℕ) (x : ℝ) (q : ℂ) : ℂ :=
  ∑ k ∈ range (n + 1), ∑ p ∈ range (n + 1),
    (((n.choose k : ℝ) * n.choose p / 4^n : ℝ) : ℂ) *
      sectorValue n (min k p) (max k p) x q

theorem analytic_tilt (n k : ℕ) (x : ℝ) :
    AnalyticAt ℂ (tilt n k x) 0 :=
  (show Differentiable ℂ (tilt n k x) by unfold tilt; fun_prop).analyticAt 0

theorem surface_nonempty {S : Finset (Gap n)} (hS : S ∈ surfaces n) : S.Nonempty :=
  nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1

theorem analytic_sectorValue (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x) :
    AnalyticAt ℂ (sectorValue n k p x) 0 :=
  (analytic_sectorBulk n k _).add <| (analytic_tilt n k x).mul <|
    (surfaces n).analyticAt_fun_sum fun _ hS =>
      analytic_correction hkp hpn hx _ _ (surface_nonempty hS)

theorem analytic_normalized (n : ℕ) (hx : 0 < x) :
    AnalyticAt ℂ (normalized n x) 0 :=
  (range (n+1)).analyticAt_fun_sum fun _ hk =>
    (range (n+1)).analyticAt_fun_sum fun _ hp =>
      analyticAt_const.mul <| analytic_sectorValue min_le_max
        (max_le (Nat.le_of_lt_succ (mem_range.mp hk))
          (Nat.le_of_lt_succ (mem_range.mp hp))) hx

theorem remainder_order_two (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x) :
    remainder n k p x =O[𝓝 0] (fun q => q ^ 2) :=
  have ht : tilt n k x =O[𝓝 0] (fun _ => (1 : ℂ)) :=
    (analytic_tilt n k x).continuousAt.tendsto.isBigO_one ℂ
  have hc : (fun q => ∑ S ∈ surfaces n, correction k p x (sectorShift n k) (gapRate n k p) S q)
      =O[𝓝 0] (fun q => q ^ 2) :=
    IsBigO.sum fun _ hS => correction_order_two hkp hpn hx _ _ (surface_nonempty hS)
  (ht.mul hc).congr_right (fun _ => one_mul _)

theorem sector_real_bound (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x) :
    (fun q : ℝ => sectorValue n k p x q - (LadderBox.Sector.G n k (Real.log x) q : ℂ))
      =O[𝓝 0] fun q => q^2 :=
  have ht : Tendsto Complex.ofReal (𝓝 0) (𝓝 0) :=
    Complex.ofReal_zero ▸ Complex.continuous_ofReal.tendsto 0
  have hc : (fun q : ℝ => remainder n k p x q) =O[𝓝 0] fun q => q^2 :=
    IsBigO.of_norm_left <| IsBigO.of_norm_right <| by
      simpa only [Function.comp_def, ← Complex.ofReal_pow, Complex.norm_real] using
        ((remainder_order_two hkp hpn hx).comp_tendsto ht).norm_left.norm_right
  hc.congr' ((sectorBulk_eq_G_near (hkp.trans hpn) (Real.log x)).mono fun q hq =>
    by simp only [sectorValue, hq, add_sub_cancel_left]) EventuallyEq.rfl

theorem normalized_minus_bulk (n : ℕ) (hx : 0 < x) :
    (fun q : ℝ => normalized n x q -
      (LadderBox.Sector.average n (fun k p => LadderBox.Sector.G n (min k p) (Real.log x) q) : ℂ))
      =O[𝓝 0] fun q => q^2 := by
  simp only [normalized, LadderBox.Sector.average, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_ofNat,
    ← Finset.sum_sub_distrib, ← mul_sub]
  exact IsBigO.sum fun _ hk => IsBigO.sum fun _ hp =>
    (sector_real_bound min_le_max (max_le (Nat.le_of_lt_succ (mem_range.mp hk))
      (Nat.le_of_lt_succ (mem_range.mp hp))) hx).const_mul_left _

/-- First two coefficients of the normalized gap-coordinate integral,
with explicit O(q²) remainder on the real line. -/
theorem normalized_linear (n : ℕ) (hx : 0 < x) :
    (fun q : ℝ => normalized n x q - ((1 - q*n*tieMass n*Real.log x : ℝ) : ℂ))
      =O[𝓝 0] fun q => q^2 :=
  have h : (fun q : ℝ =>
        (LadderBox.Sector.average n (fun k p => LadderBox.Sector.G n (min k p) (Real.log x) q) : ℂ)
        - ((1 - q*n*tieMass n*Real.log x : ℝ) : ℂ)) =O[𝓝 0] fun q => q^2 :=
    IsBigO.of_norm_left <| by
      simpa only [← Complex.ofReal_sub, Complex.norm_real] using
        (LadderBox.Sector.average_G_linear n (Real.log x)).norm_left
  ((normalized_minus_bulk n hx).add h).congr_left fun q => sub_add_sub_cancel _ _ _

/-- Keeping just the one- and two-gap terms in a sector produces a
holomorphic approximation with fourth-order error. -/
def truncated (n k p : ℕ) (x : ℝ) (q : ℂ) :=
  sectorBulk n k (Real.log x) q +
    tilt n k x q * ∑ S ∈ surfaces n with ¬ 3 ≤ S.card,
      correction k p x (sectorShift n k) (gapRate n k p) S q

theorem truncated_error (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x) :
    (fun q : ℂ => sectorValue n k p x q - truncated n k p x q)
      =O[𝓝 0] (fun q => q ^ 4) :=
  have ht : tilt n k x =O[𝓝 0] (fun _ => (1 : ℂ)) :=
    (analytic_tilt n k x).continuousAt.tendsto.isBigO_one ℂ
  have hc : (fun q => ∑ S ∈ surfaces n with 3 ≤ S.card,
      correction k p x (sectorShift n k) (gapRate n k p) S q)
      =O[𝓝 0] (fun q => q ^ 4) :=
    IsBigO.sum fun _ hS => correction_order_four hkp hpn hx _ _ (mem_filter.mp hS).2
  ((ht.mul hc).congr_right (fun _ => one_mul _)).congr_left fun q => by
    simp only [sectorValue, truncated, remainder, add_sub_add_left_eq_sub, ← mul_sub]
    exact congrArg (tilt n k x q * ·) (eq_sub_iff_add_eq.mpr
      (sum_filter_add_sum_filter_not (surfaces n) (fun S => 3 ≤ S.card)
        (fun S => correction k p x (sectorShift n k) (gapRate n k p) S q)))

end
end LadderBox.OrderedGaps
