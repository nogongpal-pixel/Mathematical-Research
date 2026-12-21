import LadderBox.Quadrant
import LadderBox.DoublePrimitive
namespace LadderBox.Double
noncomputable section
open MeasureTheory Real Set Filter Topology

private theorem scaled_dilog (a : ℝ) :
    (∫ u in Ioo (0 : ℝ) 1, -log (1-(1-a)*u)/u) = Scalar.Li₂ (1-a) := by
  have hh := intervalIntegral.smul_integral_comp_mul_left
    (a := 0) (b := 1) (fun x => log (1-x)/x) (1-a)
  rw [mul_zero, mul_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, smul_eq_mul, ← integral_const_mul] at hh
  rw [Scalar.Li₂, ← hh, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  by_cases h : 1-a = 0
  · simp [h]
  · have hu' := hu.1
    field_simp

theorem integral_secondD {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi (0 : ℝ), secondD a t) = ((log a)^2 + Scalar.Li₂ (1-a))/a := by
  have img : (fun t => t/(a+t)) '' Ioi (0 : ℝ) = Ioo 0 1 := by
    refine Subset.antisymm (Set.image_subset_iff.mpr (fun t ht => ?_)) (fun u hu => ?_)
    · have ht' : 0 < t := ht
      exact ⟨div_pos ht' (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩
    · have hu' := hu.1
      have hp := sub_pos.mpr hu.2
      refine ⟨a*u/(1-u), div_pos (mul_pos ha hu') hp, ?_⟩
      field_simp
      ring
  have der : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t => t/(a+t)) (a/(a+t)^2) (Ioi 0) t := by
    intro t ht
    have ht' : 0 < t := ht
    convert ((hasDerivAt_id' t).div ((hasDerivAt_id' t).const_add a)
      (by dsimp; positivity)).hasDerivWithinAt using 1
    ring
  have inj : InjOn (fun t => t/(a+t)) (Ioi (0 : ℝ)) := by
    intro x hx y hy h
    have hx' : 0 < x := hx
    have hy' : 0 < y := hy
    dsimp at h
    field_simp at h
    nlinarith
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi der inj
    (fun u => -log (1-(1-a)*u)/u)
  rw [img, scaled_dilog] at h
  have eq : Scalar.Li₂ (1-a) =
      ∫ t in Ioi (0 : ℝ), a * (secondD a t - log a * firstD a t) := by
    refine h.trans (setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_))
    have ht' : 0 < t := ht
    have e : 1-(1-a)*(t/(a+t)) = a/(ratio a t) := by
      unfold ratio
      field_simp
      ring
    simp only [abs_of_pos (by positivity : 0 < a/(a+t)^2), smul_eq_mul, e,
      log_div ha.ne' (ratio_pos ha ht').ne', secondD, firstD]
    split <;> field_simp <;> ring
  rw [integral_const_mul, integral_sub (cut_square_der ha).2.1
    ((firstD_integral ha).1.integrable.const_mul _), integral_const_mul,
    (firstD_integral ha).2] at eq
  rw [eq]
  field_simp
  ring

/-- Iterated integral across zero. Expanding the two cuts gives
`log((st+s+t+a)/((1+s)(1+t)))` minus the restrictions to each axis
below one, with the corner value added back. -/
def across (a t s : ℝ) :=
  (cut log (ratio a t) s - if t < 1 then cut log a s else 0) / t

def G (a : ℝ) := ∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), across a t s

theorem across_inner {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    IntegrableOn (across a t) (Ioi 0) ∧ (∫ s in Ioi (0 : ℝ), across a t s) = cut qlog a t := by
  unfold across
  have h := cut_log (ratio_pos ha ht)
  by_cases h₁ : t < 1
  · simp only [if_pos h₁]
    refine ⟨(h.1.integrable.sub (cut_log ha).1).div_const t, ?_⟩
    rw [integral_div, integral_sub h.1 (cut_log ha).1, h.2, (cut_log ha).2, cut, if_pos h₁]
  · simp only [if_neg h₁, sub_zero]
    exact ⟨h.1.integrable.div_const t, by rw [integral_div, h.2, cut, if_neg h₁, sub_zero]⟩

theorem G_eq {a : ℝ} (ha : 0 < a) :
    G a = ∫ t in Ioi (0 : ℝ), cut qlog a t :=
  setIntegral_congr_fun measurableSet_Ioi fun _ ht => (across_inner ha ht).2

theorem G_der (a : ℝ) (ha : 0 < a) :
    HasDerivAt G (((log a)^2 + zetaTwo - I a)/a) a := by
  have h := (cut_square_der ha).2.2
  rw [integral_secondD ha, dilog_value ha, ← add_sub_assoc] at h
  exact h.congr_of_eventuallyEq ((eventually_gt_nhds ha).mono fun _ hx => G_eq hx)

theorem G_one : G 1 = 0 := by
  rw [G_eq zero_lt_one]
  exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => by
    simp [cut, qlog, ratio, (add_pos zero_lt_one (show 0 < t from ht)).ne']

theorem G_closed {a : ℝ} (ha : 0 < a) : G a = closedG (T 1 / 2) a :=
  primitive_unique G_one G_der ha

theorem average_G {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun r => p r * G (r/x)) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), p r * G (r/x)) = T 1 - (log x)^3/6 - H x :=
  average_of_derivative G_one G_der hx


theorem across_expanded {a s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    across a t s =
      (log ((s*t+s+t+a)/((1+s)*(1+t))) -
        (if s < 1 then log ((t+a)/(1+t)) else 0) -
        (if t < 1 then log ((s+a)/(1+s)) else 0) +
        (if s < 1 ∧ t < 1 then log a else 0)) / (s*t) := by
  have he : ratio (ratio a t) s = (s*t+s+t+a)/((1+s)*(1+t)) := by
    unfold ratio
    field_simp
    ring
  rw [across, cut, he, show ratio a t = (t+a)/(1+t) by rw [ratio, add_comm a t]]
  by_cases h : t < 1 <;> by_cases h' : s < 1 <;>
    (simp [h, h', cut, ratio, add_comm a s]; field_simp)
  ring

theorem across_outer_integrable {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t => ∫ s in Ioi (0 : ℝ), across a t s) (Ioi 0) :=
  (cut_square_der ha).1.congr_fun (fun _ ht => (across_inner ha ht).2.symm) measurableSet_Ioi

end
end LadderBox.Double
