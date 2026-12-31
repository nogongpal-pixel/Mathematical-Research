module

public import MirrorPeriods.SunsetExtra.Geometry

/-!
# Differentiating the unscaled mirror coordinate
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open scoped ComplexConjugate

/-- The equal-mass sunset potential, with the positive sign on the logarithm. -/
def logAverage (n : ℕ) (y : ℂ) : ℂ := ∫ x, Complex.log (1 + y * height x) ∂torus n

/-- The holomorphic coordinate in the original variables. -/
def mirror (n : ℕ) (y : ℂ) : ℂ := y * Complex.exp (-logAverage n y)

def Stieltjes (n : ℕ) (y : ℂ) : ℂ := ∫ x, (1 + y * (height x : ℂ))⁻¹ ∂torus n

variable {n : ℕ} {y : ℂ}

@[simp] theorem mirror_zero (n : ℕ) : mirror n 0 = 0 := by
  simp [mirror]

@[simp] theorem logAverage_zero (n : ℕ) : logAverage n 0 = 0 := by
  simp [logAverage]

@[simp] theorem Stieltjes_zero (n : ℕ) : Stieltjes n 0 = 1 := by
  simp [Stieltjes]

@[simp] theorem mirror_eq_zero : mirror n y = 0 ↔ y = 0 := by
  simp [mirror,Complex.exp_ne_zero]

theorem cont_logTerm (hn : 4 ≤ n) (hy : y ∈ slit n) :
    Continuous fun x : Angles n => Complex.log (1 + y * (height x : ℂ)) := by
  exact Continuous.clog (by fun_prop) (slit_height hn hy)

theorem cont_diffTerm (hn : 4 ≤ n) (hy : y ∈ slit n) :
    Continuous fun x : Angles n => (height x : ℂ) / (1 + y * height x) := by
  exact Continuous.div (by fun_prop) (by fun_prop)
    (fun x => Complex.slitPlane_ne_zero (slit_height hn hy x))

theorem cont_invTerm (hn : 4 ≤ n) (hy : y ∈ slit n) :
    Continuous fun x : Angles n => (1 + y * (height x : ℂ))⁻¹ := by
  exact Continuous.inv₀ (by fun_prop) (fun x => Complex.slitPlane_ne_zero (slit_height hn hy x))

theorem logAverage_deriv (hn : 4 ≤ n) (hy : y ∈ slit n) :
    HasDerivAt (logAverage n) (∫ x, (height x : ℂ) / (1 + y * height x) ∂torus n) y := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((slit_open n).mem_nhds hy)
  have hc : ContinuousOn (fun p : ℂ × Angles n => (height p.2 : ℂ) / (1 + p.1 * height p.2))
      (Metric.closedBall y r ×ˢ Set.univ) := ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun _ hz => Complex.slitPlane_ne_zero (slit_height hn (hs hz.1) _))
  obtain ⟨C,hC⟩ := ((isCompact_closedBall y r).prod isCompact_univ).exists_bound_of_continuousOn hc
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z (x : Angles n) => Complex.log (1 + z * (height x : ℂ)))
    (F' := fun z x => (height x : ℂ) / (1 + z * height x))
    (Metric.closedBall_mem_nhds y hr) ?_ (int_torus (cont_logTerm hn hy))
    (cont_diffTerm hn hy |>.aestronglyMeasurable) ?_ (integrable_const C) ?_).2
  · exact ((slit_open n).eventually_mem hy).mono fun _ hz =>
      (cont_logTerm hn hz).aestronglyMeasurable
  · exact Eventually.of_forall fun x z hz => hC (z,x) ⟨hz, Set.mem_univ x⟩
  refine Eventually.of_forall fun x z hz => ?_
  simpa only [one_mul] using (((hasDerivAt_id' z).mul_const (height x : ℂ)).const_add 1).clog
    (slit_height hn (hs hz) x)

theorem mirror_deriv (hn : 4 ≤ n) (hy : y ∈ slit n) :
    HasDerivAt (mirror n) (Complex.exp (-logAverage n y) * Stieltjes n y) y := by
  have he : Stieltjes n y = 1 - y * (∫ x, (height x : ℂ) / (1 + y * height x) ∂torus n) := by
    have h₁ : (1:ℂ) = ∫ _x, (1:ℂ) ∂torus n := by simp
    rw [← integral_const_mul]
    conv_rhs => lhs; rw [h₁]
    rw [← integral_sub (integrable_const _)
      ((int_torus (cont_diffTerm hn hy)).const_mul y)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have he := Complex.slitPlane_ne_zero (slit_height hn hy x)
    field_simp
    ring
  rw [he]
  convert (hasDerivAt_id' y).mul (logAverage_deriv hn hy).neg.cexp using 1
  · rfl
  simp only [Pi.neg_apply]
  ring

private theorem positive_orientation (hn : 4 ≤ n) (hy : y ∈ slit n) :
    ∃ c : ℂ, ∀ x : Angles n, 0 < (c * (1 + y * (height x : ℂ))⁻¹).re := by
  by_cases h : y.im = 0
  · refine ⟨1,fun x => ?_⟩
    have hz := slit_height hn hy x
    rw [one_mul, Complex.inv_re]
    refine div_pos ?_ (Complex.normSq_pos.mpr (Complex.slitPlane_ne_zero hz))
    exact (Complex.mem_slitPlane_iff.mp hz).resolve_right (by simp [h])
  refine ⟨⟨1, -y.re / y.im⟩,fun x => ?_⟩
  have hx := Complex.normSq_pos.mpr (Complex.slitPlane_ne_zero (slit_height hn hy x))
  rw [← div_eq_mul_inv,Complex.div_re,← add_div]
  apply div_pos _ hx
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.one_re,Complex.one_im]
  convert (zero_lt_one : (0:ℝ) < 1) using 1
  field_simp
  ring

theorem Stieltjes_ne (hn : 4 ≤ n) (hy : y ∈ slit n) : Stieltjes n y ≠ 0 := by
  obtain ⟨c,hc⟩ := positive_orientation hn hy
  have hi := (int_torus (cont_invTerm hn hy)).const_mul c
  have hp : 0 < ∫ x, RCLike.re (c * (1 + y * (height x : ℂ))⁻¹) ∂torus n := by
    apply (integral_pos_iff_support_of_nonneg (fun x => (hc x).le) hi.re).mpr
    rw [Function.support_eq_univ (fun x => (hc x).ne')]
    simp
  intro h
  rw [integral_re hi, integral_const_mul, ← Stieltjes,h,mul_zero] at hp
  simp at hp

theorem mirror_deriv_ne (hn : 4 ≤ n) (hy : y ∈ slit n) :
    deriv (mirror n) y ≠ 0 := by
  rw [(mirror_deriv hn hy).deriv]
  exact mul_ne_zero (Complex.exp_ne_zero _) (Stieltjes_ne hn hy)

theorem mirror_analytic (hn : 4 ≤ n) (hy : y ∈ slit n) : AnalyticAt ℂ (mirror n) y := by
  refine DifferentiableOn.analyticAt ?_ ((slit_open n).mem_nhds hy)
  exact fun z hz => (mirror_deriv hn hz).differentiableAt.differentiableWithinAt

theorem mirror_strictDeriv (hn : 4 ≤ n) (hy : y ∈ slit n) :
    HasStrictDerivAt (mirror n) (Complex.exp (-logAverage n y) * Stieltjes n y) y := by
  rw [← (mirror_deriv hn hy).deriv]
  exact (mirror_analytic hn hy).hasStrictDerivAt

theorem mirror_strictDeriv_zero (hn : 4 ≤ n) : HasStrictDerivAt (mirror n) 1 0 := by
  simpa using mirror_strictDeriv hn (zero_slit n)

end MirrorPeriods.Sunset
