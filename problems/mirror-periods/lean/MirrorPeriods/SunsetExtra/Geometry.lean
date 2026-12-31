module

public import MirrorPeriods.Sunset.Potential
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# A compact region separated from the sunset branch cut
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

def mass (n : ℕ) : ℝ := (n:ℝ)^2

def threshold (n : ℕ) : ℂ := -(mass n : ℂ)⁻¹

/-- The natural domain of the logarithm in the sunset coordinate. -/
def slit (n : ℕ) : Set ℂ := {y | 1 + y * (mass n : ℂ) ∈ Complex.slitPlane}

/-- A compact enclosure for the component over the open target disk. -/
def shield (n : ℕ) : Set ℂ :=
  {y | ‖y * (mass n : ℂ)‖ ≤ 1 + 99/100 * ‖1 + y * (mass n : ℂ)‖}

variable {n : ℕ} {y : ℂ}

theorem mass_pos (hn : 4 ≤ n) : 0 < mass n := by
  exact pow_pos (Nat.cast_pos.mpr (by omega)) _

theorem mass_ne (hn : 4 ≤ n) : (mass n : ℂ) ≠ 0 := by
  exact_mod_cast (mass_pos hn).ne'

theorem threshold_mul (hn : 4 ≤ n) : threshold n * (mass n : ℂ) = -1 := by
  simp [threshold, mass_ne hn]

theorem slit_open (n : ℕ) : IsOpen (slit n) := by
  exact Complex.isOpen_slitPlane.preimage (continuous_const.add (continuous_id.mul continuous_const))

theorem zero_slit (n : ℕ) : (0 : ℂ) ∈ slit n := by
  simp [slit]

theorem threshold_shield (hn : 4 ≤ n) : threshold n ∈ shield n := by
  simp only [shield, Set.mem_ofPred_eq, threshold_mul hn]
  simp

theorem threshold_off (hn : 4 ≤ n) : threshold n ∉ slit n := by
  simp [slit,threshold_mul hn]

theorem shield_norm (hy : y ∈ shield n) : ‖y * (mass n : ℂ)‖ ≤ 199 := by
  have h := norm_add_le (1:ℂ) (y * (mass n : ℂ))
  rw [norm_one] at h
  change ‖y * (mass n : ℂ)‖ ≤ 1 + 99/100 * ‖1 + y * (mass n : ℂ)‖ at hy
  linarith

theorem shield_compact (hn : 4 ≤ n) : IsCompact (shield n) := by
  apply (isCompact_closedBall (0:ℂ) (199/mass n)).of_isClosed_subset
  · exact isClosed_le (by fun_prop) (by fun_prop)
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right,le_div_iff₀ (mass_pos hn)]
  simpa only [norm_mul, Complex.norm_of_nonneg (mass_pos hn).le] using shield_norm hz

private theorem shield_scalar {z : ℂ} (hz : ‖z‖ ≤ 1 + 99/100 * ‖1+z‖)
    (h : 1+z ∉ Complex.slitPlane) : z = -1 := by
  simp [Complex.mem_slitPlane_iff] at h
  have he : (z.re : ℂ) = z := Complex.ext rfl (by simp [h.2])
  have h₁ : z.re ≤ 0 := by linarith [h.1]
  rw [← he, ← Complex.ofReal_one, ← Complex.ofReal_add] at hz
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos h₁,abs_of_nonpos h.1] at hz
  exact Complex.ext (by simp; linarith) (by simp [h.2])

theorem shield_cases (hn : 4 ≤ n) (hy : y ∈ shield n) :
    y ∈ slit n ∨ y = threshold n := by
  by_cases h : y ∈ slit n
  · exact Or.inl h
  exact Or.inr (mul_right_cancel₀ (mass_ne hn) ((shield_scalar hy h).trans (threshold_mul hn).symm))

theorem height_split (hn : 4 ≤ n) (y : ℂ) (x : Angles n) :
    1 + y * (height x : ℂ) = (1 - (scaled x : ℂ)) +
      (1 + y * (mass n : ℂ)) * (scaled x : ℂ) := by
  have h : height x = mass n * scaled x := (mul_div_cancel₀ (height x) (mass_pos hn).ne').symm
  rw [h,Complex.ofReal_mul]
  ring

theorem slit_height (hn : 4 ≤ n) (hy : y ∈ slit n) (x : Angles n) :
    1 + y * (height x : ℂ) ∈ Complex.slitPlane := by
  change 1 + y * (mass n : ℂ) ∈ Complex.slitPlane at hy
  rw [height_split hn]
  set z := 1 + y * (mass n : ℂ)
  simp [Complex.mem_slitPlane_iff] at hy ⊢
  rcases (scaled_nn x).eq_or_lt with h|h
  · simp [← h]
  rcases hy with h'|h'
  · exact Or.inl (add_pos_of_nonneg_of_pos (sub_nonneg.mpr (scaled_le x)) (mul_pos h' h))
  exact Or.inr ⟨h',h.ne'⟩

private theorem shield_lower_scalar {z : ℂ} {t : ℝ}
    (hz : ‖z‖ ≤ 1 + 99/100 * ‖1+z‖) (ht : 0 ≤ t) (hu : t ≤ 1) :
    1 - t ≤ 199 * ‖1 + z * (t:ℂ)‖ := by
  have h₁ := norm_add_le (1 + z*(t:ℂ)) (-(z*(t:ℂ)))
  rw [add_neg_cancel_right, norm_one, norm_neg,norm_mul,Complex.norm_of_nonneg ht] at h₁
  have h₂ := norm_sub_le (1 + z*(t:ℂ)) (1 - (t:ℂ))
  rw [show (1 : ℂ) + z * t - (1 - t) = (1+z)*t by ring,
    norm_mul,Complex.norm_of_nonneg ht, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_of_nonneg (sub_nonneg.mpr hu)] at h₂
  push_cast at h₂
  linarith [mul_le_mul_of_nonneg_right hz ht]

theorem shield_lower (hn : 4 ≤ n) (hy : y ∈ shield n) (x : Angles n) :
    1 - scaled x ≤ 199 * ‖1 + y * (height x : ℂ)‖ := by
  have h := shield_lower_scalar hy (scaled_nn x) (scaled_le x)
  have e : mass n * scaled x = height x := mul_div_cancel₀ _ (mass_pos hn).ne'
  simpa only [mul_assoc,← Complex.ofReal_mul,e] using h

theorem shield_upper (hn : 4 ≤ n) (hy : y ∈ shield n) (x : Angles n) :
    ‖1 + y * (height x : ℂ)‖ ≤ 200 := by
  apply (norm_add_le _ _).trans
  rw [norm_one,norm_mul,Complex.norm_of_nonneg (show 0 ≤ height x from sq_nonneg ‖walk x‖)]
  have h := shield_norm hy
  rw [norm_mul, Complex.norm_of_nonneg (mass_pos hn).le] at h
  linarith only [h, mul_le_mul_of_nonneg_left (show height x ≤ mass n from height_bound x)
    (norm_nonneg y)]

theorem shield_inv_bound (hn : 4 ≤ n) (hy : y ∈ shield n)
    {x : Angles n} (hx : scaled x < 1) :
    ‖1 + y * (height x : ℂ)‖⁻¹ ≤ 199 * reciprocal x := by
  have h := shield_lower hn hy x
  have h₁ : 0 < ‖1 + y * (height x : ℂ)‖ := by linarith
  rw [reciprocal,← div_eq_mul_inv,le_div_iff₀ (sub_pos.mpr hx),inv_mul_le_iff₀ h₁]
  simpa only [mul_comm] using h

end MirrorPeriods.Sunset
