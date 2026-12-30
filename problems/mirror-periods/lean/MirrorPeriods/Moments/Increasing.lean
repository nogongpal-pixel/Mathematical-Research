module

public import MirrorPeriods.Moments.Convolution

/-!
# Preservation of increasing log-concavity by convolution with a decreasing sequence
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

variable {a b c : ℕ → ℝ}

def rise (c : ℕ → ℝ) (n : ℕ) := c (n+1) - c n
def fall (b : ℕ → ℝ) (n : ℕ) := b n - b (n+1)

theorem rise_conv (a b : ℕ → ℝ) (n : ℕ) :
    rise (conv a b) n = b 0 * a (n+1) - conv a (fall b) n := by
  rw [rise, conv_sum, sum_range_succ' _ (n+1), conv_sum, conv_sum]
  simp only [fall, sub_mul, sum_sub_distrib, Nat.sub_zero, Nat.add_sub_add_right]
  ring

theorem rise_decreases (ha : Ratios a) (hd : Antitone b) :
    Antitone (fun n => rise (conv a b) n / a (n+1)) := by
  intro i j hij
  simpa only [rise_conv, sub_div, mul_div_cancel_right₀ _ (ha.pos _).ne',
    sub_le_sub_iff_left] using
    conv_quotient (b := fall b) ha (fun k => sub_nonneg.mpr (hd (Nat.le_succ k))) 1 hij

theorem normalized_rise (ha : Ratios a) (hm : Monotone a)
    (hb : ∀ i, 0 < b i) (hd : Antitone b) :
    Antitone (fun n => rise (conv a b) n / conv a b (n+1)) := by
  intro i j hij
  have he := div_le_div₀
    (div_nonneg (sub_nonneg.mpr (conv_mono ha.pos hm hb (Nat.le_succ i))) (ha.pos (i+1)).le)
    (rise_decreases ha hd hij) (div_pos (conv_pos ha.pos hb (i+1)) (ha.pos (i+1)))
    (conv_quotient ha (fun k => (hb k).le) 0 (Nat.succ_le_succ hij))
  simpa only [Nat.add_zero, div_div_div_cancel_right₀ (ha.pos _).ne', rise] using he

theorem ratios_of_rise (hc : ∀ i, 0 < c i) (hr : Antitone (fun n => rise c n / c (n+1))) :
    Ratios c := by
  refine ⟨hc, fun {i j} hij => ?_⟩
  have h := hr hij
  simp only [rise, sub_div, div_self (hc _).ne', sub_le_sub_iff_left,
    div_le_div_iff₀ (hc _) (hc _)] at h
  simpa only [ratio, div_le_div_iff₀ (hc _) (hc _), mul_comm] using h

theorem conv_ratios (ha : Ratios a) (hm : Monotone a)
    (hb : ∀ i, 0 < b i) (hd : Antitone b) : Ratios (conv a b) :=
  ratios_of_rise (conv_pos ha.pos hb) (normalized_rise ha hm hb hd)

structure Rising (u : ℝ) (a : ℕ → ℝ) : Prop where
  ratios : Ratios a
  mono : Monotone (tilt a u)

theorem Rising.convolution {u : ℝ} (ha : Rising u a)
    (hu : 0 < u) (hb : ∀ i, 0 < b i) (hd : Antitone (tilt b u)) : Rising u (conv a b) := by
  have hp := ha.ratios.tilted hu
  have hpos : ∀ i, 0 < tilt b u i := fun i => div_pos (hb i) (pow_pos hu i)
  exact ⟨of_tilted ((conv_tilt a b u).symm ▸ conv_ratios hp ha.mono hpos hd) hu,
    (conv_tilt a b u).symm ▸ conv_mono hp.pos ha.mono hpos⟩

end MirrorPeriods.Moments
