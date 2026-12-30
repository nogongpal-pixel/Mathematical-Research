module

public import MirrorPeriods.Moments.Advance

/-!
# Grid moment formulas and convolution of independent factors
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

def qPoch (q u : ℝ) (m : ℕ) := ∏ i ∈ range m, factor q u i
def qHarm (q u : ℝ) (m : ℕ) := ∑ i ∈ range m, change q u i

/-- The constants are total mass and mean height at exponent zero. -/
def Law (q : ℝ) (p F H : ℕ → ℝ) : Prop :=
  F 0 = 1 ∧ H 0 = 0 ∧ ∃ a b : ℝ, 0 < a ∧ ∀ m,
    Jet (sampled p q m) (a*F m) ((b-H m)*(a*F m))

variable {q u : ℝ} {p r F G H K : ℕ → ℝ}

theorem Law.conv (hp : Law q p F H) (hr : Law q r G K) :
    Law q (Moments.conv r p) (fun m => F m * G m) (fun m => H m + K m) := by
  obtain ⟨hf, hh, a, b, ha, hp⟩ := hp
  obtain ⟨hg, hk, c, d, hc, hr⟩ := hr
  refine ⟨by simp [hf, hg], by simp [hh, hk], a*c, b+d, mul_pos ha hc, fun m => ?_⟩
  rw [conv_comm, sampled_conv]
  simpa only [add_sub_add_comm, add_mul, mul_add, mul_comm, mul_left_comm, mul_assoc] using (hp m).mul (hr m)

theorem Param.all_samples (h : Param q u) {a b : ℝ}
    (h0 : Jet (sampled (weight q u) q 0) a (b*a)) (m : ℕ) :
    Jet (sampled (weight q u) q m) (a*qPoch q u m)
      ((b-qHarm q u m)*(a*qPoch q u m)) := by
  induction m with
  | zero => simpa [qPoch, qHarm] using h0
  | succ m ih =>
    simpa only [qPoch, qHarm, prod_range_succ, sum_range_succ, sub_add_eq_sub_sub,
      mul_comm, mul_left_comm, mul_assoc] using h.advance ih

theorem Param.law (h : Param q u) : Law q (weight q u) (qPoch q u) (qHarm q u) := by
  obtain ⟨a, b, ha, h0⟩ := h.jet_exists 0
  refine ⟨by simp [qPoch], by simp [qHarm], a, b/a, ha, h.all_samples ?_⟩
  simpa only [div_mul_cancel₀ _ ha.ne'] using h0

end MirrorPeriods.Moments
