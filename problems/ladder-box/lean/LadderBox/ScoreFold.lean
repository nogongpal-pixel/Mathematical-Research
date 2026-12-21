import LadderBox.Observables
import LadderBox.LogIntegralPlus

/-! # Folding the two logarithmic score integrals under inversion -/

noncomputable section
namespace LadderBox.Obs
open Real MeasureTheory Set Filter Topology
open LadderBox.Sector

/-- The logarithmic primitive of log(1 + t) on the positive half-line. -/
def D (z : ℝ) := Scalar.I (1+z) - zetaNat 2

theorem D_integral {z : ℝ} (hz : 0 < z) :
    D z = ∫ s, log (1 + z*s) / s ∂unit := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := (0:ℝ)) (b := 1)
    (fun t => log (1 - t) / t) (-z)
  rw [smul_eq_mul, mul_zero, mul_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo] at h
  rw [D, Scalar.I_eq_zeta_sub_Li₂ (add_pos zero_lt_one hz), sub_add_eq_sub_sub,
    sub_self, zero_sub, Scalar.Li₂, ← h, sub_neg_eq_add, add_sub_cancel_left, unit,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo (fun s hs => ?_)
  simp only [neg_mul, sub_neg_eq_add, div_neg]
  field_simp [hs.1.ne']

theorem D_one : D 1 = zetaNat 2 / 2 := by
  rw [D_integral zero_lt_one]
  simpa only [div_eq_inv_mul, one_mul] using Scalar.integral_log_plus

private theorem deriv_D {x : ℝ} (hx : 0 < x) :
    HasDerivAt D (log (1 + x) / x) x := by
  have h := add_pos zero_lt_one hx
  have hd := ((Scalar.deriv_I h).comp x ((hasDerivAt_id' x).const_add 1)).sub_const (zetaNat 2)
  rw [Scalar.f_eq h, if_neg (by linarith : 1+x ≠ 1), add_sub_cancel_left,
    mul_one, div_right_comm, mul_div_cancel_left₀ _ h.ne'] at hd
  exact hd

theorem D_inversion {x : ℝ} (hx : 0 < x) :
    D x + D x⁻¹ = zetaNat 2 + log x ^ 2 / 2 := by
  let g := fun t : ℝ => D t + D t⁻¹ - log t ^ 2 / 2
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt g 0 t := by
    convert ((deriv_D ht).add ((deriv_D (inv_pos.mpr ht)).comp t (hasDerivAt_inv ht.ne'))).sub
      (((hasDerivAt_log ht.ne').pow 2).div_const 2) using 1
    rw [show 1 + t⁻¹ = (1+t)/t by field_simp; ring,
      log_div (add_pos zero_lt_one ht).ne' ht.ne']
    field_simp
    ring
  have hc : g x = g 1 :=
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd t ht).deriv) hx (show (0 : ℝ) < 1 from zero_lt_one)
  simp only [g, inv_one, D_one, log_one] at hc
  linarith

private def basis (i j : ℕ) (u : ℝ × ℝ) : ℝ :=
  (exp (-u.1) * centered u.1 ^ i) * (exp (-u.2) * centered u.2 ^ j)

private theorem basis_int (i j : ℕ) : Integrable (basis i j) rays :=
  (Ratio.score_pow_integrable i).mul_prod (Ratio.score_pow_integrable j)

private def mom (i : ℕ) := ∫ u, exp (-u) * centered u ^ i ∂Ratio.ray

private theorem basis_eval (i j : ℕ) : (∫ u, basis i j u ∂rays) = mom i * mom j :=
  integral_prod_mul (fun u => exp (-u) * centered u ^ i) (fun u => exp (-u) * centered u ^ j)

private theorem mom_zero : mom 0 = 1 := by
  simpa only [mom, pow_zero, mul_one] using integral_exp_neg_Ioi_zero

private theorem mom_one : mom 1 = 0 := by
  simpa only [mom, centered, pow_one] using Ratio.score_first

private theorem mom_two : mom 2 = zetaNat 2 := Ratio.score_second
private theorem mom_three : mom 3 = -2 * zetaNat 3 := Ratio.score_third

/-- The logarithmic ratio is the difference of independent centered logarithms. -/
def folded (L : ℝ) (u : ℝ × ℝ) :=
  weight u * (centered u.1 * (zetaNat 2 + (L + centered u.1 - centered u.2)^2 / 2))

private theorem split_folded (L : ℝ) (u : ℝ × ℝ) :
    folded L u =
      (zetaNat 2 + L^2/2) * basis 1 0 u + L * basis 2 0 u +
      (1/2) * basis 3 0 u + (-L) * basis 1 1 u +
      (-1) * basis 2 1 u + (1/2) * basis 1 2 u := by
  dsimp only [folded, basis, weight]
  ring

private theorem sum_int {f g : ℝ × ℝ → ℝ} (hf : Integrable f rays)
    (hg : Integrable g rays) : Integrable (fun u => f u + g u) rays := hf.add hg

theorem folded_eval (L : ℝ) :
    (∫ u, folded L u ∂rays) = zetaNat 2 * L - zetaNat 3 := by
  have h₁ := (basis_int 1 0).const_mul (zetaNat 2 + L^2/2)
  have h₂ := (basis_int 2 0).const_mul L
  have h₃ := (basis_int 3 0).const_mul (1/2)
  have h₄ := (basis_int 1 1).const_mul (-L)
  have h₅ := (basis_int 2 1).const_mul (-1)
  have h₆ := (basis_int 1 2).const_mul (1/2)
  simp only [split_folded]
  rw [integral_add (sum_int (sum_int (sum_int (sum_int h₁ h₂) h₃) h₄) h₅) h₆,
    integral_add (sum_int (sum_int (sum_int h₁ h₂) h₃) h₄) h₅, integral_add (sum_int (sum_int h₁ h₂) h₃) h₄,
    integral_add (sum_int h₁ h₂) h₃, integral_add h₁ h₂]
  simp only [integral_const_mul, basis_eval, mom_one, mom_zero, mom_two, mom_three]
  ring

private theorem rays_positive :
    ∀ᵐ u ∂rays, 0 < u.1 ∧ 0 < u.2 :=
  (Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
    (ae_restrict_mem measurableSet_Ioi)).and
  (Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
    (ae_restrict_mem measurableSet_Ioi))

private def gap (x : ℝ) (u : ℝ × ℝ) := ∫ s, ell (x*s) u / s ∂unit

private theorem gap_eq {x : ℝ} (hx : 0 < x) (u : ℝ × ℝ) (hu : 0 < u.1) (hv : 0 < u.2) :
    gap x u = D (x * u.1 / u.2) := by
  rw [gap, D_integral (div_pos (mul_pos hx hu) hv)]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only [ell]
  rw [div_mul_eq_mul_div, mul_right_comm x u.1 s]

private theorem fold_point {x : ℝ} (hx : 0 < x) (u : ℝ × ℝ) (hu : 0 < u.1) (hv : 0 < u.2) :
    weight u * (centered u.1 * gap x u) +
      weight u.swap * (centered u.swap.2 * gap x⁻¹ u.swap) = folded (log x) u := by
  rw [gap_eq hx u hu hv, gap_eq (inv_pos.mpr hx) u.swap hv hu,
    show weight u.swap = weight u by exact mul_comm _ _]
  simp only [Prod.fst_swap, Prod.snd_swap, ← mul_add]
  rw [show x⁻¹ * u.2 / u.1 = (x * u.1 / u.2)⁻¹ by field_simp,
    D_inversion (div_pos (mul_pos hx hu) hv), log_div (mul_pos hx hu).ne' hv.ne',
    log_mul hx.ne' hu.ne', folded]
  dsimp only [centered]
  ring

private theorem slide {x : ℝ} (g : ℝ × ℝ → ℝ)
    (h : Integrable (fun w : ℝ × ℝ × ℝ =>
      weight w.2 * (g w.2 * ell (x*w.1) w.2) / w.1) (unit.prod rays)) :
    Integrable (fun u => weight u * (g u * gap x u)) rays ∧
    (∫ s, (∫ u, weight u * (g u * ell (x*s) u) ∂rays) / s ∂unit) =
      ∫ u, weight u * (g u * gap x u) ∂rays := by
  have he (u : ℝ × ℝ) :
      (∫ s, weight u * (g u * ell (x*s) u) / s ∂unit) =
        weight u * (g u * gap x u) := by
    simp only [gap, mul_div_assoc, integral_const_mul]
  refine ⟨h.integral_prod_right.congr (ae_of_all _ he), ?_⟩
  simp_rw [← integral_div]
  refine (integral_integral_swap (f := fun s u =>
    weight u * (g u * ell (x*s) u) / s) h).trans ?_
  exact integral_congr_ae (ae_of_all _ he)


/-- Swap the numerator and denominator in the second score. The two primitives
then have reciprocal arguments, so only centered moments through degree three remain. -/
theorem inversion_of_integrable {x : ℝ} (hx : 0 < x)
    (ha : Integrable (fun w : ℝ × ℝ × ℝ =>
      weight w.2 * (centered w.2.1 * ell (x*w.1) w.2) / w.1) (unit.prod rays))
    (hb : Integrable (fun w : ℝ × ℝ × ℝ =>
      weight w.2 * (centered w.2.2 * ell (x⁻¹*w.1) w.2) / w.1) (unit.prod rays)) :
    A x + B x⁻¹ = zetaNat 2 * log x - zetaNat 3 := by
  obtain ⟨hi, he⟩ := slide (x := x) (fun u => centered u.1) ha
  obtain ⟨hj, hf⟩ := slide (x := x⁻¹) (fun u => centered u.2) hb
  simp only [A, B, obsA, obsB]
  rw [he, hf]
  have hs := hj.swap
  let g := fun u : ℝ × ℝ => weight u * (centered u.2 * gap x⁻¹ u)
  have e : (∫ u, g u ∂rays) = (∫ u, (g ∘ Prod.swap) u ∂rays) :=
    (integral_prod_swap g).symm
  refine Eq.trans (congrArg (_ + ·) e) ?_
  refine (integral_add hi hs).symm.trans ?_
  exact (integral_congr_ae (rays_positive.mono (fun u h =>
    fold_point hx u h.1 h.2))).trans (folded_eval _)

end LadderBox.Obs
end
