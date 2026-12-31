module

public import MirrorPeriods.SunsetExtra.AmbientGamma

/-!
# The product of the two gamma kernels
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open Finset PowerSeries Filter
open scoped Topology
open MeasureTheory


def logPair (p : ℝ × ℝ) : ℂ := ((Real.log p.1 + Real.log p.2:ℝ):ℂ)

def pairMass (k : ℕ) (δ : ℝ) (p : ℝ × ℝ) :=
  Real.exp (-δ * (p.1+p.2)) * ‖jetPow (logPair p) k‖

def lagPair (a : ℂ) (m k : ℕ) (p : ℝ × ℝ) :=
  ∑ i ∈ range (k+1), lagTerm a m i p.1 * lagTerm a m (k-i) p.2

theorem pairMass_bound (k : ℕ) (δ : ℝ) (p : ℝ × ℝ) :
    pairMass k δ p ≤
      ∑ i ∈ range (k+1), logMass 0 i δ p.1 * logMass 0 (k-i) δ p.2 := by
  rw [pairMass, logPair, Complex.ofReal_add, jetPow_add]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le).trans_eq ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  change Real.exp _ * ‖logAtom i p.1 * logAtom (k-i) p.2‖ = _
  rw [norm_mul, logAtom_norm, logAtom_norm, logMass, logMass, mul_add, Real.exp_add]
  ring

theorem pairMass_nonneg (k : ℕ) (δ : ℝ) (p : ℝ × ℝ) : 0 ≤ pairMass k δ p :=
  mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

theorem pairMass_int (k : ℕ) {δ : ℝ} (hδ : 0 < δ) : Integrable (pairMass k δ) quadrant := by
  have hi (i : ℕ) := (logMass_int 0 i hδ).mul_prod (logMass_int 0 (k-i) hδ)
  refine (integrable_finsetSum (range (k+1)) (fun i _ => hi i)).mono'
    (Measurable.aestronglyMeasurable ?_) ?_
  · unfold pairMass logPair jetPow; fun_prop
  exact ae_of_all _ (fun p => (Real.norm_of_nonneg (pairMass_nonneg _ _ _)).trans_le
    (pairMass_bound k δ p))

variable {a : ℂ}

theorem lagPair_int (ha : a.re = 1) (m k : ℕ) : Integrable (lagPair a m k) quadrant :=
  integrable_finsetSum _ (fun _ _ => (lagTerm_int ha _ _).mul_prod (lagTerm_int ha _ _))

theorem lagPair_integral (ha : a.re = 1) (m k : ℕ) :
    (∫ p, lagPair a m k p ∂quadrant) = coeff k ((lagJet a m)^2) := by
  rw [sq, ps_coeff_mul]
  unfold lagPair quadrant
  rw [integral_finsetSum _ (fun _ _ => (lagTerm_int ha _ _).mul_prod (lagTerm_int ha _ _))]
  simp only [integral_prod_mul, lagJet_coeff]

theorem lagPair_expr (a : ℂ) (m k : ℕ) (p : ℝ × ℝ) :
    lagPair a m k p = damp a p.1 * damp a p.2 * jetPow (logPair p) k *
      ((a^2*p.1*p.2)^m / (m.factorial:ℂ)^2) := by
  rw [lagPair, logPair, Complex.ofReal_add, jetPow_add, Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl (fun i _ => ?_)
  simp only [lagTerm, logAtom, jetPow, mul_pow]
  rw [← pow_mul, Nat.mul_comm 2 m, pow_mul]
  ring

theorem lagPair_initial (a : ℂ) (k : ℕ) (p : ℝ × ℝ) :
    lagPair a 0 k p = damp a p.1 * damp a p.2 * jetPow (logPair p) k := by
  simp [lagPair_expr]

theorem lagPair_norm (ha : a.re = 1) (k : ℕ) (p : ℝ × ℝ) :
    ‖lagPair a 0 k p‖ = ‖a‖^2 * pairMass k 1 p := by
  rw [lagPair_initial, norm_mul, norm_mul, damp_norm ha, damp_norm ha,
    pairMass, neg_one_mul, neg_add, Real.exp_add]
  ring

def xyArg (t : ℂ) (p : ℝ × ℝ) := t*p.1*p.2

theorem lagPair_scale (a z : ℂ) (n j k m : ℕ) (p : ℝ × ℝ) :
    lagPair a 0 k p * (bProductCoeff n j m * xyArg (a^2*z) p ^ m) =
      (weightedMoment n m j:ℂ) * z^m * lagPair a m k p := by
  rw [lagPair_initial, lagPair_expr, bProductCoeff, xyArg]
  simp only [mul_pow]
  ring

theorem pairMass_growth (δ : ℝ) (k : ℕ) (p : ℝ × ℝ) :
    pairMass k 1 p * Real.exp ((1-δ)*(p.1+p.2)) = pairMass k δ p := by
  rw [pairMass, pairMass, mul_right_comm, ← Real.exp_add]
  ring_nf

theorem lagPair_bound (ha : a.re = 1) {B : ℂ} {C δ : ℝ} (k : ℕ) {p : ℝ × ℝ}
    (hB : ‖B‖ ≤ C * Real.exp ((1-δ)*(p.1+p.2))) :
    ‖lagPair a 0 k p * B‖ ≤ (‖a‖^2 * C) * pairMass k δ p := by
  rw [norm_mul, ← pairMass_growth]
  refine (mul_le_mul_of_nonneg_left hB (norm_nonneg _)).trans_eq ?_
  rw [lagPair_norm ha, mul_mul_mul_comm]

end MirrorPeriods.Sunset