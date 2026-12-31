module

public import MirrorPeriods.MomentsExtra.NegativeAxis

/-!
# Endpoint exclusion, strict finite differences and the sharp probability theorem
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Moments

open Finset PowerSeries Filter
open scoped Topology
open MeasureTheory


variable {s : List ℝ} {τ x : ℝ} {ν : ProbabilityMeasure U}

theorem UnitParams.atom_bound (hs : UnitParams s) (hr : Represents (powerMap s τ) ν)
    (hx : x < 1) (u : U) :
    (ν : Measure U).real {u} * weightR x u ≤ Real.exp (τ * realLog s x) := by
  have h := setIntegral_le_integral (s := {u}) (int_weightR ν hx)
    (ae_of_all _ fun y => (weightR_pos hx y.2).le)
  simpa only [integral_singleton, smul_eq_mul, hs.power_real hr hx] using! h

theorem UnitParams.no_zero (hs : UnitParams s) (hr : Represents (powerMap s τ) ν)
    (hτ : 0 < τ) : (ν : Measure U) {0} = 0 := by
  rw [← measureReal_eq_zero_iff]
  by_contra hn
  have hp := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
  obtain ⟨C, hc⟩ := hs.negative_axis
  obtain ⟨r, hr'⟩ := exists_gt (C - Real.log ((ν : Measure U).real {0}) / τ)
  have ht := hs.atom_bound hr (lt_trans (neg_neg_of_pos (Real.exp_pos r)) zero_lt_one) 0
  simp only [weightR, show ((0:U) : ℝ) = 0 from rfl, mul_zero, sub_zero, inv_one, mul_one] at ht
  have hl := hc _ (Real.exp_pos r)
  rw [Real.log_exp] at hl
  have hu := Real.log_le_log hp ht
  rw [Real.log_exp] at hu
  rw [sub_lt_comm, lt_div_iff₀ hτ] at hr'
  linarith only [hu, hr', mul_le_mul_of_nonneg_left hl hτ.le]

theorem UnitParams.no_one (hs : UnitParams s) (hr : Represents (powerMap s τ) ν)
    (hτ : 0 ≤ τ) : (ν : Measure U) {1} = 0 := by
  rw [← measureReal_eq_zero_iff]
  by_contra hn
  have hp := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
  obtain ⟨d, hd, hd'⟩ := exists_between (div_pos hp (Real.exp_pos (τ * listMean s)))
  have hx := sub_lt_self (1:ℝ) hd
  have ht := (hs.atom_bound hr hx 1).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hs.realLog_le hx) hτ))
  rw [weightR, show ((1:U) : ℝ) = 1 from rfl, mul_one, sub_sub_cancel,
    ← div_eq_mul_inv, div_le_iff₀ hd] at ht
  exact (lt_div_iff₀' (Real.exp_pos _) |>.mp hd').not_ge ht

theorem UnitParams.interior (hs : UnitParams s) (hr : Represents (powerMap s τ) ν)
    (hτ : 0 < τ) : ∀ᵐ x : U ∂(ν : Measure U), 0 < (x:ℝ) ∧ (x:ℝ) < 1 := by
  have h0 : ∀ᵐ x : U ∂(ν : Measure U), x ≠ 0 := by
    simpa [ae_iff] using hs.no_zero hr hτ
  have h1 : ∀ᵐ x : U ∂(ν : Measure U), x ≠ 1 := by
    simpa [ae_iff] using hs.no_one hr hτ.le
  filter_upwards [h0, h1] with x h0 h1
  exact ⟨lt_of_le_of_ne x.2.1 (fun h => h0 (Subtype.ext h.symm)),
    lt_of_le_of_ne x.2.2 (fun h => h1 (Subtype.ext h))⟩

abbrev V := Set.Ioo (0:ℝ) 1

/-- The value at the two endpoints is immaterial for endpoint-free probabilities. -/
def openPoint (u : U) : V :=
  ⟨if (u:ℝ) ∈ V then (u:ℝ) else 1/2, by
    split
    · assumption
    norm_num [V]⟩

theorem openPoint_meas : Measurable openPoint :=
  (measurable_subtype_coe.ite
    (measurableSet_Ioo.preimage measurable_subtype_coe) measurable_const).subtype_mk

theorem UnitParams.integral_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hs : UnitParams s) (hr : Represents (powerMap s τ) ν) (hτ : 0 < τ)
    {f : ℝ → E} (hf : StronglyMeasurable f) :
    (∫ u : V, f u ∂(ν.map openPoint)) = ∫ u : U, f u ∂ν := by
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map (f := fun u : V => f u) openPoint_meas.aemeasurable
      (hf.comp_measurable measurable_subtype_coe).aestronglyMeasurable]
  refine integral_congr_ae ((hs.interior hr hτ).mono fun x hx => ?_)
  simp only [openPoint, ite_eq_left (show (x:ℝ) ∈ V from hx)]

theorem UnitParams.strict (hs : UnitParams s) (hτ : τ ∈ Set.Ioc (0:ℝ) 1) :
    Strict (powerMap s τ) := by
  obtain ⟨μ, hμ⟩ := (hs.sharp_measure (τ := τ)).mpr ⟨hτ.1.le, hτ.2⟩
  exact hμ.strict (hs.interior hμ hτ.1)

/-- A Borel probability on the open interval with all integral identities for the mirror powers,
without a restriction on the number or ordering of the parameters. -/
theorem UnitParams.open_representation (hs : UnitParams s) (hτ : τ ∈ Set.Ioc (0:ℝ) 1) :
    ∃ μ : ProbabilityMeasure V,
      (∀ z ∈ slit, powerFn s τ z = ∫ u : V, resolv z u ∂μ) ∧
      ∀ m k, diff (powerMap s τ) m k = ∫ u : V, (u:ℝ)^m * (1-(u:ℝ))^k ∂μ ∧
        0 < diff (powerMap s τ) m k := by
  obtain ⟨ν, hr, hν⟩ := hs.representation (τ := τ) ⟨hτ.1.le, hτ.2⟩
  refine ⟨ν.map openPoint, fun z hz => ?_, fun m k => ⟨?_, hs.strict hτ m k⟩⟩
  · refine (hν z hz).trans (hs.integral_open hr hτ.1 (f := resolv z) ?_).symm
    unfold resolv
    exact Measurable.stronglyMeasurable (by fun_prop)
  exact (hr.differences m k).trans
    (hs.integral_open hr hτ.1 (f := fun x => x^m * (1-x)^k)
      (Continuous.stronglyMeasurable (by fun_prop))).symm

theorem Represents.binomial {f : PS} (hr : Represents f ν) (m k : ℕ) :
    ∑ j ∈ range (k+1), (-1:ℝ)^j * (k.choose j) * coeff (m+j) f = diff f m k := by
  rw [hr.differences]
  simp_rw [hr _, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun _ _ => int_U ν (by fun_prop))]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [sub_eq_neg_add, add_pow (- (u:ℝ)) 1, one_pow, mul_one, mul_sum, pow_add,
    neg_pow (u:ℝ)]
  exact sum_congr rfl fun i _ => by ring

theorem UnitParams.strict_binomial (hs : UnitParams s) (hτ : τ ∈ Set.Ioc (0:ℝ) 1) (m k : ℕ) :
    0 < ∑ j ∈ range (k+1),
      (-1:ℝ)^j * (k.choose j) * coeff (m+j) (powerMap s τ) := by
  obtain ⟨ν, hr⟩ := (hs.sharp_measure (τ := τ)).mpr ⟨hτ.1.le, hτ.2⟩
  exact (hs.strict hτ m k).trans_eq (hr.binomial m k).symm

end MirrorPeriods.Moments
