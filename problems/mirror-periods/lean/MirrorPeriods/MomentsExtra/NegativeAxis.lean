module

public import MirrorPeriods.MomentsExtra.RealAxis

/-!
# Uniform logarithmic bound at negative infinity for all parameter lists
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Moments

open Finset PowerSeries Filter
open scoped Topology
open MeasureTheory


def productGap (f g : ℝ → ℝ) (R b : ℝ) (p : ℝ × ℝ) :=
  (softplus p.1 + softplus p.2 + b) *
    (termProfile f 0 p.1 * termProfile g 0 p.2) *
    weightR (-R) (logistic p.1 * logistic p.2)

variable {s t : List ℝ} {f g : ℝ → ℝ} {a b c R : ℝ}

theorem int_productGap (hf : ProfileLaw s f b) (hg : ProfileLaw t g c) (hR : 0 < R) (d : ℝ) :
    Integrable (productGap f g R d) ((volume : Measure ℝ).prod volume) := by
  have hi := ((hf.int_log 0).mul_prod (hg.int 0)).add ((hf.int 0).mul_prod (hg.int_log 0))
  have hj := hi.add (((hf.int 0).mul_prod (hg.int 0)).const_mul d)
  have he : Integrable (fun p : ℝ × ℝ => (softplus p.1 + softplus p.2 + d) *
      (termProfile f 0 p.1 * termProfile g 0 p.2)) ((volume : Measure ℝ).prod volume) := by
    convert hj using 1
    ext p
    simp only [Pi.add_apply, logTerm]
    ring
  refine he.mul_bdd (c := 1) ?_ (ae_of_all _ fun p => ?_)
  · apply Measurable.aestronglyMeasurable
    unfold weightR
    fun_prop
  have hx := (logistic_inside p.1).pos
  have hy := (logistic_inside p.2).pos
  have hp := mul_pos hx hy
  rw [Real.norm_of_nonneg (show 0 ≤ weightR (-R) (logistic p.1 * logistic p.2) from ?_)]
  · exact weightR_upper hR.le hp.le
  exact inv_nonneg.mpr (sub_nonneg.mpr
    (le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hR.le) hp.le) zero_le_one))

theorem gap_fold (f g : ℝ → ℝ) (R b w : ℝ) :
    (∫ z, productGap f g R b (logX w z, logY w z)) = tiltGap (combine f g) R b w := by
  simp only [productGap, ← softplus_add, term_slice, ← logistic_mul, integral_mul_const,
    integral_const_mul, pow_zero, mul_one]
  simp only [tiltGap, termProfile, combine, pow_zero, mul_one]

theorem total_combine_gap (hf : ProfileLaw s f b) (hg : ProfileLaw t g c)
    (hR : 0 < R) (d : ℝ) :
    total (tiltGap (combine f g) R d) =
      ∫ y, total (tiltGap f (R*logistic y) (softplus y + d)) * termProfile g 0 y := by
  have hi := int_productGap hf hg hR d
  have he := (integral_fold hi).2
  simp only [gap_fold, integral_prod_symm _ hi] at he
  rw [total, he]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [total, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [productGap, tiltGap, weightR]
  ring_nf

theorem product_gap_nonneg (hs : UnitParams (a::s)) (hR : 0 < R) :
    0 ≤ total (tiltGap (fullProfile (a::s)) R (reflectMean a - Real.log R)) := by
  have ha := hs.inside a List.mem_cons_self
  cases s with
  | nil =>
    refine beta_gap ha hR.le ?_
    linarith only [Real.log_le_log hR (le_add_of_nonneg_left zero_le_one)]
  | cons b s =>
  have ht : UnitParams (b::s) :=
    ⟨List.cons_ne_nil _ _, fun x hx => hs.inside x (List.mem_cons_of_mem _ hx)⟩
  rw [fullProfile, total_combine_gap (beta_law ha) ht.law hR]
  refine integral_nonneg fun y => mul_nonneg (beta_gap ha
    (mul_pos hR (logistic_inside y).pos).le ?_) (ht.law.term_pos 0 _).le
  have h := Real.log_le_log (mul_pos hR (logistic_inside y).pos)
    (le_add_of_nonneg_left zero_le_one)
  rw [Real.log_mul hR.ne' (logistic_inside y).pos.ne', logistic_exp, Real.log_exp] at h
  rw [logistic_exp]
  linarith only [h]

theorem UnitParams.negative_axis (hs : UnitParams s) :
    ∃ C : ℝ, ∀ R > 0, realLog s (-R) ≤ C - Real.log R := by
  cases s with
  | nil => exact (hs.ne rfl).elim
  | cons a s =>
  refine ⟨listMean (a::s) + reflectMean a, fun R hR => ?_⟩
  have h := product_gap_nonneg hs hR
  rw [total_tiltGap (hs.law.int 0) (hs.law.int_log 0) hR.le] at h
  have hp := tilted_pos (hs.law.int 0) (hs.law.term_pos 0)
    (lt_trans (neg_neg_of_pos hR) zero_lt_one)
  rw [realLog, sub_le_comm, sub_sub_eq_add_sub, le_div_iff₀ hp]
  linarith only [h]

variable {τ : ℝ} {ν : ProbabilityMeasure U}

theorem UnitParams.negative_lower (hs : UnitParams s)
    (hr : Represents (powerMap s τ) ν) (r : ℝ) :
    -softplus r ≤ τ * realLog s (-Real.exp r) := by
  have hp := Real.exp_pos r
  have h : -Real.exp r < 1 := lt_trans (neg_neg_of_pos hp) zero_lt_one
  rw [← Real.exp_le_exp, ← logistic_exp, hs.power_real hr h]
  have hi := integral_mono (integrable_const ((1+Real.exp r)⁻¹))
    (int_weightR ν h) (fun x => weightR_lower hp.le x.2)
  simpa [logistic] using! hi

theorem UnitParams.power_le_one (hs : UnitParams s)
    (hr : Represents (powerMap s τ) ν) : τ ≤ 1 := by
  by_contra! ht
  obtain ⟨C, hC⟩ := hs.negative_axis
  obtain ⟨r, hr'⟩ := exists_gt (max 0 ((τ*C+1)/(τ-1)))
  have hp := (le_max_left _ _).trans_lt hr'
  have he := (div_lt_iff₀ (sub_pos.mpr ht)).mp ((le_max_right _ _).trans_lt hr')
  have hh := hC _ (Real.exp_pos r)
  rw [Real.log_exp] at hh
  have hu : softplus r ≤ 1 + r := by
    have h0 : softplus 0 ≤ 1 := by
      simpa [softplus] using Real.log_le_sub_one_of_pos (x := 1 + Real.exp 0) (by positivity)
    simpa [add_comm] using (sub_le_iff_le_add.mp
      (softplus_step hp 0).2).trans (add_le_add_right h0 r)
  linarith only [hs.negative_lower hr r, hu, he,
    mul_le_mul_of_nonneg_left hh (zero_le_one.trans ht.le)]

theorem UnitParams.first_pos (hs : UnitParams s) : 0 < coeff 1 (companion s) := by
  rw [companion, coeff_mk, prodAt, sumAt]
  refine mul_pos (List.prod_pos ?_) (List.sum_pos _ ?_ ?_)
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    simpa [poch] using (hs.inside a ha).pos
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    simpa [harm] using sub_pos.mpr
      (one_lt_one_div (hs.inside a ha).pos (hs.inside a ha).lt)
  simpa using hs.ne

theorem power_first (s : List ℝ) (τ : ℝ) :
    coeff 1 (powerMap s τ) = τ * coeff 1 (companion s) := by
  have h : θ (powerMap s τ) = powerMap s τ * θ (C τ * logMap s) :=
    θ_exp _ (by simp)
  simpa [coeff_product, lower, coeff_zero_eq_constantCoeff_apply, coeff_θ, coeff_C_mul,
    log_one] using congrArg (coeff 1) h

/-- The unrestricted sharp range. The normalized list may contain repeats. -/
theorem UnitParams.sharp (hs : UnitParams s) :
    Hausdorff (powerMap s τ) ↔ τ ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨fun h => ?_, hs.hausdorff⟩
  obtain ⟨ν, hr⟩ := h.measure (powerMap_const s τ)
  have hl := h 1 0
  rw [diff, power_first] at hl
  exact ⟨nonneg_of_mul_nonneg_left hl hs.first_pos, hs.power_le_one hr⟩

/-- The equivalent measure formulation quantifies over actual Borel probabilities. -/
theorem UnitParams.sharp_measure (hs : UnitParams s) :
    (∃ ν : ProbabilityMeasure U, Represents (powerMap s τ) ν) ↔ τ ∈ Set.Icc (0:ℝ) 1 := by
  simp only [hausdorff_criterion, powerMap_const, and_true, hs.sharp]

end MirrorPeriods.Moments
