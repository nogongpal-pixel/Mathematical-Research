module

public import MirrorPeriods.SunsetExtra.RealCoefficients

/-!
# Strict sign alternation from a nonzero amplitude
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

variable {n a : ℕ} {B : ℕ → ℕ → ℝ} {A : ℕ → ℂ → ℂ} {L : ℕ → ℝ}
  {C : ℂ} {p : ℝ} {f : ℂ → ℂ}

/-- Real Taylor coefficients whose consecutive products are eventually negative. -/
def Alternates (f : ℂ → ℂ) : Prop :=
  (∀ m, (taylorCoeff f m).im = 0) ∧
    ∀ᶠ m in atTop, (taylorCoeff f m).re * (taylorCoeff f (m+1)).re < 0

def SameSign (f : ℂ → ℂ) : Prop :=
  ∀ᶠ m in atTop, 0 < (taylorCoeff f m).re * (taylorCoeff f (m+1)).re

theorem sameSign_of_limit {w : ℕ → ℝ} (hw : ∀ᶠ m in atTop, 0 < w m)
    {D : ℝ} (hD : D ≠ 0)
    (hf : Tendsto (fun m => w m * (taylorCoeff f m).re) atTop (𝓝 D)) :
    SameSign f := by
  have ht := hf.mul (hf.comp (tendsto_add_atTop_nat 1))
  have hp : 0 < D*D := by simpa only [pow_two] using sq_pos_of_ne_zero hD
  filter_upwards [hw,(tendsto_add_atTop_nat 1).eventually hw,
    ht.eventually (lt_mem_nhds hp)] with m h h' hm
  simp only [Function.comp_apply] at hm
  rw [mul_mul_mul_comm] at hm
  exact (mul_pos_iff_of_pos_left (mul_pos h h')).mp hm

theorem CoeffLimit.sameSign (hf : CoeffLimit f p C) (hC : C.re ≠ 0) : SameSign f := by
  apply sameSign_of_limit (w := fun m => (m:ℝ)^p) _ hC
  · simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp hf
  filter_upwards [eventually_gt_atTop 0] with m hm
  positivity

theorem AmbientLaw.diagonal_re (h : AmbientLaw n B A L) (hn : 4 ≤ n)
    (ha : a ≤ n-2) (m : ℕ) :
    (-rho n)^m * (taylorCoeff (diagonalDescendant n A a) m).re =
      -(descScale n a) * (taylorCoeff (normalizedLocal n A (a+2)) m).re := by
  simpa [imageTip,← Complex.ofReal_neg,← Complex.ofReal_pow] using
    congrArg Complex.re (h.diagonal_coeff_relation hn ha m)

theorem AmbientLaw.diagonal_alternates (h : AmbientLaw n B A L)
    (hn : 4 ≤ n) (ha : a ≤ n-2) (hs : SameSign (normalizedLocal n A (a+2))) :
    Alternates (diagonalDescendant n A a) := by
  refine ⟨h.diagonal_real hn ha,?_⟩
  filter_upwards [hs] with m hm
  have hp := mul_pos (sq_pos_of_ne_zero (neg_ne_zero.mpr (descScale_pos n a).ne')) hm
  rw [pow_two,mul_mul_mul_comm,← h.diagonal_re hn ha,← h.diagonal_re hn ha,
    mul_mul_mul_comm,pow_succ,← mul_assoc ((-rho n)^m),← pow_two] at hp
  have hρ := rho_pos n
  have hneg := mul_neg_of_pos_of_neg
    (sq_pos_of_ne_zero (pow_ne_zero m (neg_ne_zero.mpr hρ.ne'))) (neg_neg_of_pos hρ)
  exact ((mul_pos_iff.mp hp).resolve_left fun h => (not_lt_of_ge hneg.le) h.1).2

/-- Radius, location of all dominant singularities, and strict sign alternation. -/
def DescendantBehavior (n : ℕ) (f : ℂ → ℂ) : Prop :=
  (taylorSeries f).radius = ENNReal.ofReal (rho n) ∧
  (∀ z : ℂ, ‖z‖ = rho n → (¬ ExtendsAcross f (rho n) z ↔ z = -(rho n:ℂ))) ∧
  Alternates f

theorem AmbientLaw.diagonal_behavior (h : AmbientLaw n B A L)
    (hn : 4 ≤ n) (ha : a ≤ n-2) (he : ¬ ExtendsAcross (normalizedLocal n A (a+2)) 1 1)
    (hs : SameSign (normalizedLocal n A (a+2))) :
    DescendantBehavior n (diagonalDescendant n A a) := by
  exact ⟨h.diagonal_radius_of_singular hn ha he,fun _ hz => h.diagonal_singular_iff hn ha he hz,
    h.diagonal_alternates hn ha hs⟩

theorem AmbientLaw.nonzero_behavior (h : AmbientLaw n B A L)
    (hn : 4 ≤ n) (ha : a ≤ n-2) (hd : descConstant n A L (a+1) ≠ 0) :
    DescendantBehavior n (diagonalDescendant n A a) := by
  apply h.diagonal_behavior hn ha (h.nonzero_singular hn ha hd)
  apply (h.local_coeffLimit hn ha).sameSign
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  apply mul_ne_zero (inverseConstant_pos hn).ne'
  exact fun he => hd (Complex.ext he (h.descConstant_real hn ha))

end MirrorPeriods.Sunset
