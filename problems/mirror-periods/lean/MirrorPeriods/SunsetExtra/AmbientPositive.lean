module

public import MirrorPeriods.SunsetExtra.AmbientLaw

/-!
# Positivity of the decaying moments at the singular point
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open Finset MeasureTheory Filter
open scoped Topology
open scoped Real


def KPositive (z : ℂ) := ∃ r : ℝ, 0 < r ∧ z = (r:ℂ)

variable {z w : ℂ} {x : ℝ} {n j : ℕ}

theorem KPositive.mul (hz : KPositive z) (hw : KPositive w) : KPositive (z*w) := by
  obtain ⟨r,hr,rfl⟩ := hz
  obtain ⟨s,hs,rfl⟩ := hw
  exact ⟨_, mul_pos hr hs, (Complex.ofReal_mul _ _).symm⟩

theorem KPositive.pow (hz : KPositive z) (m : ℕ) : KPositive (z^m) := by
  obtain ⟨r,hr,rfl⟩ := hz
  exact ⟨_, pow_pos hr m, (Complex.ofReal_pow _ _).symm⟩

theorem KPositive.norm_eq (hz : KPositive z) : (‖z‖:ℂ) = z := by
  obtain ⟨r,hr,rfl⟩ := hz
  rw [Complex.norm_of_nonneg hr.le]

theorem KPositive.ne (hz : KPositive z) : z ≠ 0 := by
  obtain ⟨r,hr,rfl⟩ := hz
  exact Complex.ofReal_ne_zero.mpr hr.ne'

theorem KPositive.re_pos (hz : KPositive z) : 0 < z.re := by
  obtain ⟨r,hr,rfl⟩ := hz
  exact hr

theorem KPositive.integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hμ : 0 < μ Set.univ) (hi : Integrable f μ)
    (hp : ∀ᵐ u ∂μ, KPositive (f u)) : KPositive (∫ u, f u ∂μ) := by
  have he : Function.support (fun u => ‖f u‖) =ᵐ[μ] Set.univ := by
    filter_upwards [hp] with u hu
    exact propext ⟨fun _ => trivial, fun _ => norm_ne_zero_iff.mpr hu.ne⟩
  refine ⟨∫ u, ‖f u‖ ∂μ, ?_, ?_⟩
  · rw [integral_pos_iff_support_of_nonneg (fun _ => norm_nonneg _) hi.norm,
      measure_congr he]
    exact hμ
  rw [← integral_complex_ofReal]
  exact integral_congr_ae (hp.mono fun _ hu => hu.norm_eq.symm)

theorem posAxis_mass : 0 < posAxis Set.univ := by
  simp [posAxis, Real.volume_Ioi]

theorem quadrant_mass : 0 < quadrant Set.univ := by
  rw [quadrant, ← Set.univ_prod_univ, Measure.prod_prod]
  exact ENNReal.mul_pos posAxis_mass.ne' posAxis_mass.ne'

theorem besselI_positive (hx : 0 < x) : KPositive (besselI x) := by
  let f (i : ℕ) := ‖bCoeff false i * (x:ℂ)^i‖
  refine ⟨∑' i, f i, ?_, ?_⟩
  · have h := (bessel_hasSum false x).summable.norm.le_tsum 0 (fun _ _ => norm_nonneg _)
    exact lt_of_lt_of_le (by simp [bCoeff, bWeight]) h
  rw [Complex.ofReal_tsum]
  have h := bessel_norm_hasSum false (x:ℂ)
  rw [Complex.norm_of_nonneg hx.le] at h
  exact h.tsum_eq.symm

theorem kCore_positive {t : ℝ} (ht : 0 < t) (x : ℝ) :
    KPositive (kCore 1 x t) := by
  refine ⟨Real.exp (-t-x/t) / t, by positivity, ?_⟩
  simp [kCore, Complex.ofReal_exp]

theorem besselK_positive (hx : 0 < x) : KPositive (besselK x) := by
  have h := KPositive.integral posAxis_mass
    (kCore_int 1 (show 0 < (x:ℂ).re from hx))
    (ae_posAxis.mono fun _ ht => kCore_positive ht x)
  obtain ⟨r,hr,he⟩ := h
  exact ⟨r/2, by positivity, by rw [besselK, kIntegral, he]; simp⟩

theorem kIntegrand_positive (hn : 0 < n) (j : ℕ) (hx : 0 < x)
    {u : ℝ × ℝ} (hu : 0 < u.1 ∧ 0 < u.2) : KPositive (kIntegrand n j x u) := by
  have hd (v : ℝ) : KPositive (damp 1 v) :=
    ⟨Real.exp (-v), Real.exp_pos _, by simp [damp, Complex.ofReal_exp]⟩
  have ha : KPositive (kArg n x u) := by
    obtain ⟨ha,hb⟩ := hu
    exact ⟨x*u.1*u.2/(n:ℝ)^2, by positivity, by simp [kArg, xyArg]⟩
  obtain ⟨r,hr,he⟩ := ha
  rw [kIntegrand, kProduct, he]
  exact ((hd _).mul (hd _)).mul (((besselI_positive hr).pow _).mul
    ((besselK_positive hr).pow _))

theorem kTerm_positive (hn : 0 < n) (hj : 0 < j) : KPositive (kTerm n j 1) := by
  obtain ⟨_,hi,hb⟩ := kMajorant_exists hn j zero_lt_one (kRate_tip hn hj)
  have h : Integrable (kIntegrand n j 1) quadrant :=
    hi.mono' (kIntegrand_meas _ _ _).aestronglyMeasurable
      (ae_quadrant.mono (hb 1 Complex.one_re.ge le_rfl))
  refine KPositive.integral quadrant_mass h ?_
  filter_upwards [ae_quadrant] with u hu
  simpa using kIntegrand_positive hn j zero_lt_one hu

theorem kTerm_one_pos (hn : 0 < n) (hj : 0 < j) :
    0 < (kTerm n j 1).re :=
  (kTerm_positive hn hj).re_pos

theorem ambientRegular_one (n : ℕ) (z : ℂ) :
    ambientRegular n 1 z = -2 * kTerm n 1 z := by
  simp [ambientRegular, sum_range_succ, besselFactor, ambientLead_zero]

theorem ambientRegular_one_negative (hn : 0 < n) : (ambientRegular n 1 1).re < 0 := by
  rw [ambientRegular_one]
  simp [Complex.mul_re, kTerm_one_pos hn (show 0 < 1 by decide)]

end MirrorPeriods.Sunset