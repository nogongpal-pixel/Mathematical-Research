module

public import MirrorPeriods.MomentsExtra.Bernstein
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Hausdorff's moment criterion with probability measures on the unit interval
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Moments

open Finset PowerSeries Filter
open scoped Topology
open MeasureTheory


abbrev U := Set.Icc (0:ℝ) 1

def Represents (f : PS) (μ : ProbabilityMeasure U) : Prop :=
  ∀ k : ℕ, coeff k f = ∫ x : U, (x : ℝ)^k ∂μ

variable {f : PS} {μ : ProbabilityMeasure U}

private theorem approx_exists (hf : Hausdorff f) (h0 : constantCoeff f = 1) (n : ℕ) :
    ∃ μ : ProbabilityMeasure U, ∀ k : ℕ,
      ∫ x : U, (x : ℝ)^k ∂μ =
        ∑ j ∈ range (n+1), bernWeight f 0 n j * ((j:ℝ)/n)^k := by
  let t : ℕ → U := fun j => ⟨min ((j:ℝ)/n) 1, le_min (by positivity) zero_le_one,
    min_le_right _ _⟩
  let ν : ℕ → Measure U :=
    fun j => ENNReal.ofReal (bernWeight f 0 n j) • Measure.dirac (t j)
  have hν (j : ℕ) : 0 ≤ bernWeight f 0 n j :=
    mul_nonneg (Nat.cast_nonneg _) (hf _ _)
  have hm : IsProbabilityMeasure (∑ j ∈ range (n+1), ν j) := by
    constructor
    simp only [Measure.finsetSum_apply, ν, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hν j), bern_weight_sum,
      coeff_zero_eq_constantCoeff_apply, h0, ENNReal.ofReal_one]
  refine ⟨⟨_, hm⟩, fun k => ?_⟩
  change ∫ x : U, (x:ℝ)^k ∂(∑ j ∈ range (n+1), ν j) = _
  rw [integral_finsetSum_measure (fun j _ => (integrable_dirac
    (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  refine sum_congr rfl fun j hj => ?_
  have hle : (j:ℝ)/n ≤ 1 := by
    by_cases hn : n = 0
    · simp [hn]
    exact (div_le_one (by positivity : 0 < (n:ℝ))).mpr
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hj)))
  simp [integral_smul_measure, ENNReal.toReal_ofReal (hν j), t, min_eq_left hle]

/-- A normalized completely monotone sequence is represented by a Borel probability. -/
theorem Hausdorff.measure (hf : Hausdorff f) (h0 : constantCoeff f = 1) :
    ∃ μ : ProbabilityMeasure U, Represents f μ := by
  let moments : ProbabilityMeasure U → ℕ → ℝ :=
    fun ν k => ∫ x : U, (x:ℝ)^k ∂ν
  have hc : Continuous moments := continuous_pi fun k =>
    ProbabilityMeasure.continuous_integral_continuousMap
      (⟨fun x : U => (x:ℝ)^k, continuous_subtype_val.pow k⟩ : C(U, ℝ))
  have ht := tendsto_pi_nhds.mpr (fun k => lim_bern f k)
  suffices hu : (fun k => coeff k f) ∈ Set.range moments by
    obtain ⟨ν, hν⟩ := hu
    exact ⟨ν, fun k => (congrFun hν k).symm⟩
  refine (isCompact_range hc).isClosed.mem_of_tendsto ht (Eventually.of_forall fun n => ?_)
  obtain ⟨ν, hν⟩ := approx_exists hf h0 n
  exact ⟨ν, funext hν⟩

theorem int_U {E : Type*} [NormedAddCommGroup E] {g : U → E}
    (μ : ProbabilityMeasure U) (hc : Continuous g) : Integrable g μ :=
  hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem Represents.differences (hr : Represents f μ) (m k : ℕ) :
    diff f m k = ∫ x : U, (x:ℝ)^m * (1-(x:ℝ))^k ∂μ := by
  induction k generalizing m with
  | zero => simpa [diff] using hr m
  | succ k ih =>
  rw [diff, ih, ih, ← integral_sub (int_U μ (by fun_prop)) (int_U μ (by fun_prop))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [pow_succ]
  ring

theorem Represents.hausdorff (hr : Represents f μ) : Hausdorff f := by
  intro m k
  rw [hr.differences]
  exact integral_nonneg fun x =>
    mul_nonneg (pow_nonneg x.2.1 _) (pow_nonneg (sub_nonneg.mpr x.2.2) _)

theorem Represents.strict (hr : Represents f μ)
    (hi : ∀ᵐ x : U ∂(μ : Measure U), 0 < (x:ℝ) ∧ (x:ℝ) < 1) : Strict f := by
  intro m k
  rw [hr.differences]
  have hp : ∀ᵐ x : U ∂(μ : Measure U), 0 < (x:ℝ)^m * (1-(x:ℝ))^k :=
    hi.mono fun _ hx => mul_pos (pow_pos hx.1 m) (pow_pos (sub_pos.mpr hx.2) k)
  rw [integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ h => h.le)
    (int_U μ (by fun_prop))]
  refine lt_of_lt_of_le (show 0 < (μ : Measure U) Set.univ by simp) (measure_mono_ae ?_)
  exact hp.mono fun _ hx _ => hx.ne'

theorem Represents.const_eq_one (hr : Represents f μ) : constantCoeff f = 1 := by
  simpa [coeff_zero_eq_constantCoeff_apply] using hr 0

theorem hausdorff_criterion : (∃ μ : ProbabilityMeasure U, Represents f μ) ↔
    Hausdorff f ∧ constantCoeff f = 1 :=
  ⟨fun ⟨_, h⟩ => ⟨h.hausdorff, h.const_eq_one⟩, fun ⟨hd, hc⟩ => hd.measure hc⟩

end MirrorPeriods.Moments
