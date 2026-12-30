import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Local one-dimensional estimates for K3-midpoint.tex, §§5–6.
The hypotheses on slopes and Taylor remainders are local inputs. -/

open MeasureTheory Set
open scoped Interval

namespace K3.Cells

private theorem reflect_estimate {h a b E : ℝ} {f : ℝ → ℝ} (hh : 0 < h)
    (hab : a ≤ b) (hi : IntervalIntegrable f volume a b)
    (bound : ∀ x ∈ Icc a b, |f x + f (a + b - x)| ≤ 2 * E) :
    |(∫ x in a..b, f x) / h| ≤ (b - a) / h * E := by
  have hr : IntervalIntegrable (fun x ↦ f (a+b-x)) volume a b := by
    simpa only [add_sub_cancel_left, add_sub_cancel_right] using (hi.comp_sub_left (a+b)).symm
  have hb : ‖∫ x in a..b, f x + f (a+b-x)‖ ≤ (2 * E) * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const
      (fun x hx ↦ (Real.norm_eq_abs _).trans_le (bound x
        (Ioc_subset_Icc_self ((uIoc_of_le hab) ▸ hx))))
  rw [Real.norm_eq_abs, intervalIntegral.integral_add hi hr,
    intervalIntegral.integral_comp_sub_left, add_sub_cancel_left, add_sub_cancel_right,
    ← two_mul, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num),
    abs_of_nonneg (sub_nonneg.mpr hab)] at hb
  rw [abs_div, abs_of_pos hh, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hh]
  linarith only [hb]

private theorem midpoint_error {c d w l₁ l₂ u₁ u₂ ε : ℝ}
    (hl₁ : |l₁ - (c - w)| ≤ ε) (hl₂ : |l₂ - (d - w)| ≤ ε)
    (hu₁ : |u₁ - (c + w)| ≤ ε) (hu₂ : |u₂ - (d + w)| ≤ ε) :
    |(max l₁ l₂ + min u₁ u₂) - (c + d)| ≤ 2 * ε := by
  have ha := (abs_max_sub_max_le_max _ _ _ _).trans (max_le hl₁ hl₂)
  have hb := (abs_min_sub_min_le_max _ _ _ _).trans (max_le hu₁ hu₂)
  simp only [max_sub_sub_right, min_add_add_right] at ha hb
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp ha, abs_le.mp hb, max_add_min c d])

private theorem pair_error {a b M c d ε η : ℝ} {e₁ e₂ : ℝ → ℝ}
    (he : |a + b - (c + d)| ≤ 2 * ε)
    (h₁ : ∀ x ∈ Icc a b, |e₁ x - M/2 * (x-c)^2| ≤ η)
    (h₂ : ∀ x ∈ Icc a b, |e₂ x - M/2 * (x-d)^2| ≤ η) (x : ℝ) (hx : x ∈ Icc a b) :
    |(e₂ x - e₁ x) + (e₂ (a+b-x) - e₁ (a+b-x))| ≤
      2 * (2 * η + |M| * |c - d| * ε) := by
  have hy : a + b - x ∈ Icc a b := ⟨le_sub_iff_add_le.mpr (add_le_add_right hx.2 a), sub_le_iff_le_add'.mpr (add_le_add_left hx.1 b)⟩
  have hp : |M * (c-d) * (a+b-(c+d))| ≤ |M| * |c-d| * (2 * ε) := by
    simpa only [abs_mul] using mul_le_mul_of_nonneg_left he (abs_nonneg (M * (c-d)))
  exact abs_le.mpr (by
    constructor <;> linarith only [abs_le.mp hp, abs_le.mp (h₁ _ hx),
      abs_le.mp (h₁ _ hy), abs_le.mp (h₂ _ hx), abs_le.mp (h₂ _ hy)])

/-- The true overlap length multiplies the error. No positive lower bound on it is needed. -/
theorem overlap_flux {h M c d w l₁ l₂ u₁ u₂ ε η : ℝ} (hh : 0 < h)
    (hl₁ : |l₁ - (c - w)| ≤ ε) (hl₂ : |l₂ - (d - w)| ≤ ε)
    (hu₁ : |u₁ - (c + w)| ≤ ε) (hu₂ : |u₂ - (d + w)| ≤ ε)
    (hab : max l₁ l₂ ≤ min u₁ u₂) {e₁ e₂ : ℝ → ℝ}
    (hi : IntervalIntegrable (fun x ↦ e₂ x - e₁ x) volume (max l₁ l₂) (min u₁ u₂))
    (h₁ : ∀ x ∈ Icc (max l₁ l₂) (min u₁ u₂), |e₁ x - M/2 * (x-c)^2| ≤ η)
    (h₂ : ∀ x ∈ Icc (max l₁ l₂) (min u₁ u₂), |e₂ x - M/2 * (x-d)^2| ≤ η) :
    |(∫ x in max l₁ l₂..min u₁ u₂, e₂ x - e₁ x) / h| ≤
      (min u₁ u₂ - max l₁ l₂) / h * (2 * η + |M| * |c - d| * ε) :=
  reflect_estimate hh hab hi (pair_error (midpoint_error hl₁ hl₂ hu₁ hu₂) h₁ h₂)

/-- Reduces the error bound of (14) to the stated powers whenever the curvature,
centre separation, endpoint perturbation and Taylor bounds have these scales. -/
theorem flux_scale {h r L A B C Q w ε η M c d : ℝ} (hh : 0 < h) (hw : 0 ≤ w)
    (hε : ε = B * h^2 / (r * L^2)) (hη : η = C * h^3 / (r * L^2))
    (h0 : 0 ≤ ε) (hM : |M| * |c - d| ≤ A * h)
    (hQ : |Q| ≤ w / h * (2 * η + |M| * |c - d| * ε)) :
    |Q| ≤ w / h * ((2*C + A*B) * h^3 / (r * L^2)) := by
  refine hQ.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg hw hh.le))
  refine (add_le_add_right (mul_le_mul_of_nonneg_right hM h0) _).trans_eq ?_
  rw [hη, hε]
  ring

/-- Horizontal flux bound from (10) and a Taylor error for the inverse slope.
Here `m = sᵢ + h/2` and `b` is the actual switch of the two affine costs. -/
theorem horizontal_flux {a h m b ω D K E : ℝ} {χ S : ℝ → ℝ} (hh : 0 < h)
    (hm : m = a + h/2) (hb : b = (∫ v in a..a+h, χ v) / h)
    (hi : IntervalIntegrable χ volume a (a+h))
    (ht : ∀ v ∈ Icc a (a+h), |χ v - χ m - D * (v-m)| ≤ E)
    (hK : 0 ≤ K) (hs : |S b - m| ≤ K * |b - χ m|) :
    |ω * h * (S b - m)| ≤ |ω| * h * (K * E) := by
  have hmean : |b - χ m| ≤ E := by
    have hp : ∀ v ∈ Icc a (a+h),
        |(χ v - χ m) + (χ (a + (a+h) - v) - χ m)| ≤ 2 * E := by
      intro v hv
      have hw : a + (a+h) - v ∈ Icc a (a+h) :=
        ⟨le_sub_iff_add_le.mpr (add_le_add_right hv.2 a), sub_le_iff_le_add'.mpr
          (add_le_add_left hv.1 (a+h))⟩
      exact abs_le.mpr (by
        constructor <;> linarith only [abs_le.mp (ht _ hv),
          abs_le.mp (ht _ hw), congrArg (fun z : ℝ ↦ D * z) hm])
    have hr := reflect_estimate (E := E) hh (le_add_of_nonneg_right hh.le)
      (hi.sub (intervalIntegrable_const (c := χ m))) hp
    simpa only [intervalIntegral.integral_sub hi intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
      sub_div, mul_div_cancel_left₀ _ hh.ne', div_self hh.ne', one_mul, hb] using hr
  rw [abs_mul, abs_mul, abs_of_pos hh]
  exact mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left hmean hK))
    (mul_nonneg (abs_nonneg _) hh.le)

/-- Integrated row estimate (12), before splitting the neighboring rows into overlap
intervals. `q` is their combined flux density. `hA` is the pointwise width estimate;
`hM` is the fundamental theorem of calculus for the smooth inverse coordinate. -/
theorem row_area {A M q : ℝ → ℝ} {a b h ω C s left right : ℝ}
    (hab : a ≤ b) (iA : IntervalIntegrable A volume a b)
    (iM : IntervalIntegrable M volume a b) (iq : IntervalIntegrable q volume a b)
    (hA : ∀ v ∈ Icc a b, |A v - ω * h * M v - q v| ≤ C * h^3)
    (hM : (∫ v in a..b, M v) = right - left) :
    |(∫ v in a..b, A v) - ω * (h^2 / (1 + h^2)) -
      (ω*h*(right - s - h/2) - ω*h*(left - s + h/2)) - (∫ v in a..b, q v)|
        ≤ C * h^3 * (b-a) + |ω| * h^4 := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (C := C * h^3) (a := a) (b := b) (f := fun v ↦ A v - ω * h * M v - q v)
    (fun x hx ↦ (Real.norm_eq_abs _).trans_le (hA x
      (Ioc_subset_Icc_self ((uIoc_of_le hab) ▸ hx))))
  rw [Real.norm_eq_abs, intervalIntegral.integral_sub (iA.sub (iM.const_mul (ω*h))) iq,
    intervalIntegral.integral_sub iA (iM.const_mul (ω*h)), intervalIntegral.integral_const_mul,
    hM, abs_of_nonneg (sub_nonneg.mpr hab)] at hi
  have ht : |ω * (h^2 - h^2/(1+h^2))| ≤ |ω| * h^4 := by
    have he : h^2 - h^2/(1+h^2) = h^4/(1+h^2) := by
      field_simp
      ring
    rw [he, abs_mul, abs_of_nonneg (show 0 ≤ h^4/(1+h^2) by positivity)]
    exact mul_le_mul_of_nonneg_left
      (div_le_self (by positivity) (le_add_of_nonneg_right (sq_nonneg h))) (abs_nonneg _)
  refine le_trans ?_ ((abs_add_le _ _).trans (add_le_add hi ht))
  exact le_of_eq (congrArg (fun t : ℝ ↦ |t|) (by ring))

/-- The interior strip uses both row neighbors, each with multiplicity one. -/
theorem interior_width {h M P₀ Pp Pm W₀ Wp Wm C : ℝ} (hh : 0 < h)
    (hΔ : |(Wp - 2*W₀ + Wm) / h^2 - M| ≤ C * h^2) :
    |(Pp - 2*P₀ + Pm)/h - (1:ℝ)*h*M -
      (((Pp-Wp) - (P₀-W₀))/h + ((Pm-Wm) - (P₀-W₀))/h)| ≤ C * h^3 := by
  have iden : (Pp - 2*P₀ + Pm)/h - (1:ℝ)*h*M -
      (((Pp-Wp) - (P₀-W₀))/h + ((Pm-Wm) - (P₀-W₀))/h) =
      h * ((Wp - 2*W₀ + Wm) / h^2 - M) := by
    field_simp
    ring
  rw [iden, abs_mul, abs_of_pos hh]
  exact (mul_le_mul_of_nonneg_left hΔ hh.le).trans_eq (by ring)

/-- At the seam the Neumann source cancels the lower edge `|v|`.
The curvature has half weight and the one cross-row flux retains full weight. -/
theorem boundary_width {h M P₀ Pp W₀ Wp C v : ℝ} (hh : 0 < h)
    (hΔ : |2*(Wp - W₀) / h^2 - M - 2*|v|/h| ≤ C * h^2) :
    |((Pp - P₀)/h - |v|) - (1/2:ℝ)*h*M -
      ((Pp-Wp) - (P₀-W₀))/h| ≤ (C/2) * h^3 := by
  have iden : ((Pp - P₀)/h - |v|) - (1/2:ℝ)*h*M - ((Pp-Wp) - (P₀-W₀))/h =
      (h/2) * (2*(Wp - W₀)/h^2 - M - 2*|v|/h) := by
    field_simp
    ring
  rw [iden, abs_mul, abs_of_pos (half_pos hh)]
  exact (mul_le_mul_of_nonneg_left hΔ (half_pos hh).le).trans_eq (by ring)

end K3.Cells
