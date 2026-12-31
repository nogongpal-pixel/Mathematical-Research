module

public import MirrorPeriods.SunsetExtra.AmbientEntire

/-!
# Angular representation and directional growth of the Bessel series
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open Finset MeasureTheory Filter
open scoped Topology
open scoped ComplexConjugate


theorem angular_sum {g p : Phase → ℂ} (hg : Continuous g) (hp : Continuous p)
    (hn : ∀ t, ‖p t‖ = 1) (w : ℂ) :
    HasSum (fun k : ℕ => w^k / (k.factorial:ℂ) * ∫ t, g t * p t ^ k ∂angular)
      (∫ t, g t * Complex.exp (w * p t) ∂angular) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  simp_rw [← integral_const_mul]
  refine hasSum_integral_of_dominated_convergence
    (fun k _ => (‖w‖^k / (k.factorial:ℝ)) * C) ?_ ?_
    (ae_of_all _ fun _ => (Real.summable_pow_div_factorial _).mul_right C)
    (integrable_const _) ?_
  · exact fun k => Continuous.aestronglyMeasurable (by fun_prop)
  · intro k
    refine ae_of_all _ fun t => ?_
    rw [norm_mul, norm_mul, norm_pow, hn t, one_pow, mul_one, norm_div,
      norm_pow, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hC t (Set.mem_univ _)) (by positivity)
  refine ae_of_all _ fun t => ?_
  rw [Complex.exp_eq_exp_ℂ]
  refine ((NormedSpace.expSeries_div_hasSum_exp (w * p t)).mul_left (g t)).congr_fun ?_
  intro k
  rw [mul_pow]
  ring

theorem angular_fourier (w : ℂ) (k : ℕ) :
    (∫ t, Complex.exp (w * step t) * conj (step t)^k ∂angular) =
      w^k / (k.factorial:ℂ) := by
  have h := angular_sum (g := fun t => conj (step t)^k) (by fun_prop)
    continuous_step norm_step w
  simp only [← map_pow, mul_comm (conj _), orthogonal] at h
  simp only [← map_pow]
  apply h.unique
  refine (hasSum_ite_eq k (w^k / (k.factorial:ℂ))).congr_fun (fun j => ?_)
  by_cases he : j = k <;> simp [he]

def phaseCoeff (w : ℂ) (t : Phase) := w * ((2 * (step t).re : ℝ):ℂ)

@[fun_prop] theorem phaseCoeff_cont (w : ℂ) : Continuous (phaseCoeff w) :=
  continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_const.mul (Complex.continuous_re.comp continuous_step)))

theorem angular_bessel (w : ℂ) :
    besselI (w^2) = ∫ t, Complex.exp (phaseCoeff w t) ∂angular := by
  have h := angular_sum (g := fun t => Complex.exp (w * step t)) (p := fun t => conj (step t))
    (by fun_prop) (by fun_prop) (fun t => by simp [norm_step]) w
  simp only [angular_fourier, ← Complex.exp_add, ← mul_add, Complex.add_conj] at h
  refine (bessel_hasSum false _).unique (h.congr_fun ?_)
  intro k
  simp only [bCoeff, bWeight, Bool.false_eq_true, ite_false, Complex.ofReal_one]
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  ring

theorem phaseCoeff_norm (w : ℂ) (t : Phase) : ‖phaseCoeff w t‖ ≤ 2 * ‖w‖ := by
  have hb := Complex.abs_re_le_norm (step t)
  rw [norm_step] at hb
  rw [phaseCoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two,
    mul_comm (2:ℝ) ‖w‖]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right zero_le_two hb) (norm_nonneg _)

theorem phaseCoeff_re (w : ℂ) (t : Phase) : (phaseCoeff w t).re ≤ 2 * |w.re| := by
  have hb := Complex.abs_re_le_norm (step t)
  rw [norm_step] at hb
  rw [phaseCoeff, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  exact (le_abs_self _).trans ((abs_mul _ _).trans_le
    (mul_le_of_le_one_right (abs_nonneg _) hb))

theorem besselI_bound (w : ℂ) : ‖besselI (w^2)‖ ≤ Real.exp (2*|w.re|) := by
  rw [angular_bessel]
  have hb (t : Phase) : ‖Complex.exp (phaseCoeff w t)‖ ≤ Real.exp (2*|w.re|) := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (phaseCoeff_re _ _)
  simpa using norm_integral_le_of_norm_le_const (μ := angular) (ae_of_all _ hb)

theorem phase_diff (w : ℂ) (t : Phase) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    ‖Complex.exp (phaseCoeff w t) - Complex.exp (phaseCoeff (r*w) t)‖ ≤
      Real.exp (2*|w.re|) * (2*‖w‖) * (1-r) := by
  let f (u : ℝ) := Complex.exp (u * phaseCoeff w t)
  have hd (u : ℝ) : HasDerivAt f (f u * phaseCoeff w t) u := by
    simpa [f] using! ((hasDerivAt_id' u).ofReal_comp.mul_const (phaseCoeff w t)).cexp
  have hb (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) : ‖f u * phaseCoeff w t‖ ≤
      Real.exp (2*|w.re|) * (2*‖w‖) := by
    rw [norm_mul]
    refine mul_le_mul ?_ (phaseCoeff_norm _ _) (norm_nonneg _) (Real.exp_pos _).le
    rw [show f u = Complex.exp (u * phaseCoeff w t) by rfl, Complex.norm_exp,
      Complex.re_ofReal_mul, Real.exp_le_exp]
    exact (mul_le_mul_of_nonneg_left (phaseCoeff_re _ _) hu.1).trans
      (mul_le_of_le_one_left (by positivity) hu.2)
  have hm := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hd u).hasDerivWithinAt) hb hr (Set.right_mem_Icc.mpr zero_le_one)
  simpa only [f, Complex.ofReal_one, one_mul, Real.norm_of_nonneg (sub_nonneg.mpr hr.2),
    phaseCoeff, mul_assoc] using hm

theorem besselI_diff (w : ℂ) {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) :
    ‖besselI (w^2) - besselI ((v:ℂ)*w^2)‖ ≤
      Real.exp (2*|w.re|) * (2*‖w‖) * (1-v) := by
  have hs : Real.sqrt v ∈ Set.Icc (0:ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr hv.2⟩
  have hl : v ≤ Real.sqrt v := Real.le_sqrt_of_sq_le (by
    rw [sq]; exact mul_le_of_le_one_right hv.1 hv.2)
  have he : (v:ℂ)*w^2 = ((Real.sqrt v:ℂ)*w)^2 := by
    rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt hv.1]
  have hi (u : ℂ) : Integrable (fun t => Complex.exp (phaseCoeff u t)) angular :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  rw [he, angular_bessel, angular_bessel, ← integral_sub (hi _) (hi _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sub_le_sub_left hl 1) (by positivity))
  simpa using norm_integral_le_of_norm_le_const (μ := angular)
    (ae_of_all _ fun t => phase_diff w t hs)

end MirrorPeriods.Sunset