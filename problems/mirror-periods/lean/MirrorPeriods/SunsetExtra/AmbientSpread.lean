module

public import MirrorPeriods.SunsetExtra.AmbientProduct
public import Mathlib.Analysis.Complex.SqrtDeriv

/-!
# Convex domains of convergence for damped Bessel representations
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open Finset MeasureTheory Filter
open scoped Topology
open scoped Real


def spread (t : ℂ) := Real.sqrt ((‖t‖ + t.re)/2)

@[fun_prop] theorem spread_cont : Continuous spread := by
  unfold spread
  fun_prop

theorem spread_nn (t : ℂ) : 0 ≤ spread t := Real.sqrt_nonneg _

theorem spread_sq (w : ℂ) : spread (w^2) = |w.re| := by
  rw [spread, norm_pow, Complex.sq_norm, Complex.normSq_apply, sq w, Complex.mul_re]
  rw [show (w.re*w.re+w.im*w.im+(w.re*w.re-w.im*w.im))/2 = w.re^2 by ring]
  exact Real.sqrt_sq_eq_abs _

theorem spread_scale (t : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    spread (t*x) = spread t * Real.sqrt x := by
  rw [spread, spread, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    ← add_mul, ← div_mul_eq_mul_div, Real.sqrt_mul' _ hx]

theorem spread_argument (t : ℂ) : 0 ≤ (‖t‖ + t.re)/2 := by
  have h := (neg_abs_le t.re).trans' (neg_le_neg (Complex.abs_re_le_norm t))
  linarith

theorem complex_root_sq (t : ℂ) : (Complex.sqrt t)^2 = t := by
  by_cases ht : t = 0
  · simp [ht]
  rw [sqrt_eq_exp ht, sq, ← Complex.exp_add, add_halves, Complex.exp_log ht]

theorem spread_lt_one {t : ℂ} : spread t < 1 ↔ ‖t‖ + t.re < 2 := by
  rw [spread, Real.sqrt_lt (spread_argument _) zero_le_one, one_pow,
    div_lt_iff₀ zero_lt_two, one_mul]

def ambientDomain (a : ℂ) := {z : ℂ | spread (a^2 * z) < 1}
def smallDomain (a : ℂ) := {z : ℂ | ‖a^2 * z‖ < 1}

theorem ambientDomain_open (a : ℂ) : IsOpen (ambientDomain a) :=
  isOpen_lt (spread_cont.comp (continuous_const.mul continuous_id)) continuous_const

theorem smallDomain_open (a : ℂ) : IsOpen (smallDomain a) :=
  isOpen_lt (continuous_const.mul continuous_id).norm continuous_const

theorem smallDomain_zero (a : ℂ) : 0 ∈ smallDomain a := by
  simp [smallDomain]

theorem smallDomain_subset (a : ℂ) : smallDomain a ⊆ ambientDomain a := by
  intro z hz
  exact spread_lt_one.mpr ((add_lt_add hz ((Complex.re_le_norm _).trans_lt hz)).trans_eq
    one_add_one_eq_two)

theorem blend_spread {t u : ℂ} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrs : r+s=1) (ht : spread t < 1) (hu : spread u < 1) :
    spread (r*t+s*u) < 1 := by
  rw [spread_lt_one, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  refine lt_of_le_of_lt (add_le_add_left (norm_add_le _ _) _) ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hr, Real.norm_of_nonneg hs, add_add_add_comm,
    ← mul_add, ← mul_add]
  have hb : r*(‖t‖+t.re) + s*(‖u‖+u.re) < r*2+s*2 := by
    rcases hr.eq_or_lt with h | h
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left
        (spread_lt_one.mp ht).le hr) (mul_lt_mul_of_pos_left (spread_lt_one.mp hu) (by linarith))
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (spread_lt_one.mp ht) h)
      (mul_le_mul_of_nonneg_left (spread_lt_one.mp hu).le hs)
  rwa [← add_mul, hrs, one_mul] at hb

theorem ambientDomain_convex (a : ℂ) : Convex ℝ (ambientDomain a) := by
  intro x hx y hy r s hr hs hrs
  change spread (a^2*(r • x + s • y)) < 1
  rw [Complex.real_smul, Complex.real_smul, mul_add, mul_left_comm (a^2) (r:ℂ),
    mul_left_comm (a^2) (s:ℂ)]
  exact blend_spread hr hs hrs hx hy

variable {a z : ℂ}

theorem ambientDomain_slit (ha : a.re = 1) (hz : z ∈ ambientDomain a) :
    1-z ∈ Complex.slitPlane := by
  by_cases hi : z.im = 0
  · refine Or.inl ?_
    rw [Complex.sub_re, Complex.one_re, sub_pos]
    by_contra! h
    have he : (z.re:ℂ) = z := Complex.ext rfl hi.symm
    change spread (a^2*z) < 1 at hz
    rw [← he, spread_scale _ (zero_le_one.trans h), spread_sq, ha, abs_one, one_mul] at hz
    exact hz.not_ge (Real.one_le_sqrt.mpr h)
  exact Or.inr (by simpa using hi)

theorem damping_exists (hz : 1-z ∈ Complex.slitPlane) :
    ∃ a : ℂ, a.re = 1 ∧ z ∈ ambientDomain a := by
  by_cases hi : z.im = 0
  · refine ⟨1,rfl,spread_lt_one.mpr ?_⟩
    have hr : z.re < 1 := by simpa [Complex.slitPlane, hi] using hz
    have he : (z.re:ℂ) = z := Complex.ext rfl hi.symm
    rw [one_pow, one_mul, ← he, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
    rcases le_total 0 z.re with h | h
    · rw [abs_of_nonneg h]; linarith
    rw [abs_of_nonpos h, neg_add_cancel]; norm_num
  let w := Complex.sqrt z
  have hw : w^2 = z := complex_root_sq z
  have him : w.im ≠ 0 := by
    intro h
    exact hi (by rw [← hw, sq, Complex.mul_im, h]; ring)
  let b : ℂ := 1 + (w.re/w.im:ℝ)*Complex.I
  have hb : (b*w).re = 0 := by
    simp [b, Complex.mul_re, him]
  refine ⟨b, by simp [b], ?_⟩
  change spread (b^2*z) < 1
  rw [← hw, ← mul_pow, spread_sq, hb, abs_zero]; exact zero_lt_one

end MirrorPeriods.Sunset