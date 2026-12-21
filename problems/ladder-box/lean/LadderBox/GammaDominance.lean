import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Gamma-variable domination for finite ladder boxes

In the coordinates of (2), the measure is Lebesgue measure on an open
positive orthant.  The objective is one integrable majorant simultaneously
valid for nearby complex shapes, powers of the coefficient budget, and any
fixed differentiated logarithms.  All constants are explicit.
-/

noncomputable section
namespace LadderBox

open MeasureTheory Real Finset

variable {ι κ : Type*} [Fintype ι]

/-- Lebesgue measure on a finite product of positive half-lines. -/
abbrev positiveOrthant (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => volume.restrict (Set.Ioi (0 : ℝ)))

/-- A one-dimensional Gamma integrand, indexed by shape minus one. -/
def gammaFactor (a x : ℝ) := exp (-x) * x ^ a

/-- A one-dimensional majorant allowing arbitrary fixed log derivatives. -/
def gammaGuard (d δ : ℝ) (m : ℕ) (x : ℝ) :=
  ((m.factorial : ℝ) / δ ^ m) * (gammaFactor d x + gammaFactor (-d) x)

/-- One integrable product, independent of the varying parameter. -/
def gammaEnvelope (C R d δ : ℝ) (m : ι → ℕ) (t : ι → ℝ) :=
  C ^ R * ∏ i, gammaGuard d δ (m i) (t i)

/-- Sum of absolute logarithms controls all ratios of positive coordinates. -/
def gammaLogSize (t : ι → ℝ) := ∑ i, |log (t i)|

theorem ae_positiveOrthant (ι : Type*) [Fintype ι] :
    ∀ᵐ t ∂positiveOrthant ι, ∀ i, 0 < t i := by
  rw [positiveOrthant, ← Measure.restrict_pi_pi]
  exact (ae_restrict_mem (MeasurableSet.univ_pi fun i => measurableSet_Ioi)).mono
    (fun _ h => Set.mem_univ_pi.mp h)

/-- Real Gamma integrability in the shape-minus-one convention. -/
theorem gammaFactor_integrable {a : ℝ} (ha : -1 < a) :
    Integrable (gammaFactor a) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  simpa only [gammaFactor, IntegrableOn, add_sub_cancel_right] using
    (GammaIntegral_convergent (show 0 < a + 1 by linarith))

theorem gammaProduct_integrable {a : ι → ℝ} (ha : ∀ i, -1 < a i) :
    Integrable (fun t => ∏ i, gammaFactor (a i) (t i)) (positiveOrthant ι) :=
  Integrable.fintype_prod (f := fun i => gammaFactor (a i))
    (μ := fun _ : ι => volume.restrict (Set.Ioi (0 : ℝ)))
    (fun i => gammaFactor_integrable (ha i))

theorem gammaFactor_integral {a : ℝ} (ha : -1 < a) :
    (∫ t in Set.Ioi (0 : ℝ), gammaFactor a t) = Gamma (a+1) := by
  simpa only [gammaFactor, add_sub_cancel_right] using
    (Gamma_eq_integral (show 0 < a + 1 by linarith)).symm

theorem gammaProduct_integral {a : ι → ℝ} (ha : ∀ i, -1 < a i) :
    (∫ t, ∏ i, gammaFactor (a i) (t i) ∂positiveOrthant ι) = ∏ i, Gamma (a i + 1) :=
  (integral_fintype_prod_eq_prod (fun i => gammaFactor (a i))
    (μ := fun _ : ι => volume.restrict (Set.Ioi (0 : ℝ)))).trans
    (prod_congr rfl (fun i _ => gammaFactor_integral (ha i)))

theorem gammaGuard_integrable {d : ℝ} (hd : 0 ≤ d) (hd' : d < 1) (δ : ℝ) (m : ℕ) :
    Integrable (gammaGuard d δ m) (volume.restrict (Set.Ioi (0 : ℝ))) :=
  ((gammaFactor_integrable (show -1 < d by linarith)).add
    (gammaFactor_integrable (show -1 < -d by linarith))).const_mul _

theorem gammaEnvelope_integrable {d : ℝ} (hd : 0 ≤ d) (hd' : d < 1)
    (C R δ : ℝ) (m : ι → ℕ) :
    Integrable (gammaEnvelope C R d δ m) (positiveOrthant ι) :=
  (Integrable.fintype_prod (f := fun i => gammaGuard d δ (m i))
    (μ := fun _ : ι => volume.restrict (Set.Ioi (0 : ℝ)))
    (fun i => gammaGuard_integrable hd hd' δ (m i))).const_mul _

theorem gammaLogSize_nonneg (t : ι → ℝ) : 0 ≤ gammaLogSize t :=
  sum_nonneg (fun _ _ => abs_nonneg _)

theorem gammaLogSize_single (t : ι → ℝ) (i : ι) :
    |log (t i)| ≤ gammaLogSize t :=
  single_le_sum (f := fun j => |log (t j)|) (fun _ _ => abs_nonneg _) (mem_univ i)

/-- The same bound covers repeated indices and constant coefficients. -/
theorem gammaRatio_le {t : ι → ℝ} (ht : ∀ i, 0 < t i) (i j : ι) :
    t i / t j ≤ exp (2 * gammaLogSize t) :=
  calc
    _ = exp (log (t i) - log (t j)) := by rw [exp_sub, exp_log (ht i), exp_log (ht j)]
    _ ≤ _ := exp_le_exp.mpr (by
      linarith [le_abs_self (log (t i)), neg_le_abs (log (t j)),
        gammaLogSize_single t i, gammaLogSize_single t j])

/-- A finite sum of weighted ratios admits a single coefficient budget.
The index set can be flattened from a family of polynomial monomials. -/
theorem gammaRatioSum_le {t : ι → ℝ} (ht : ∀ i, 0 < t i)
    (s : Finset κ) (u v : κ → ι) {c : κ → ℝ} (hc : ∀ k ∈ s, 0 ≤ c k)
    {B : ℝ} (hB : 0 ≤ B) :
    B + ∑ k ∈ s, c k * (t (u k) / t (v k)) ≤
      (B + ∑ k ∈ s, c k) * exp (2 * gammaLogSize t) :=
  calc
    _ ≤ B * exp (2 * gammaLogSize t) + ∑ k ∈ s, c k * exp (2 * gammaLogSize t) :=
      add_le_add (le_mul_of_one_le_right hB (one_le_exp
        (mul_nonneg zero_le_two (gammaLogSize_nonneg t))))
        (sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (gammaRatio_le ht _ _) (hc k hk))
    _ = _ := by rw [add_mul, sum_mul]

/-- A small positive exponent is enough for any fixed log power. -/
theorem log_power_guard (x : ℝ) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    |log x| ^ m ≤ (m.factorial : ℝ) / δ ^ m * exp (δ * |log x|) :=
  have h := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m) :
    (0 : ℝ) < m.factorial)).mp (pow_div_factorial_le_exp (δ * |log x|)
      (mul_nonneg hδ.le (abs_nonneg _)) m)
  calc
    _ ≤ exp (δ * |log x|) * (m.factorial : ℝ) / δ ^ m :=
      (le_div_iff₀ (pow_pos hδ _)).mpr (by simpa only [mul_pow, mul_comm] using h)
    _ = _ := by ring

end LadderBox
end
