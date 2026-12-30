module

public import MirrorPeriods.Moments.Sampling

/-!
# A single grid step and its logarithmic increment
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

def increment (x y : ℝ) := 1 / (1-x) - 1 / (1-y)

def factor (q u : ℝ) (m : ℕ) := (1-u*q^m)/(1-q*q^m)
def change (q u : ℝ) (m : ℕ) := increment (u*q^m) (q*q^m)

variable {x y a b c q u : ℝ} {m : ℕ}

theorem increment_eq (hx : Inside x) (hy : Inside y) (a b : ℝ) :
    -x*a + (1-x)*(b*a) = -y*((1-x)/(1-y)*a) +
      (1-y)*((b-increment x y)*((1-x)/(1-y)*a)) := by
  unfold increment
  field_simp [hx.sub.ne', hy.sub.ne']
  ring

theorem advance {f g : PS} (hx : Inside x) (hy : Inside y)
    (he : line x * f = line y * g) (hf : Jet f a (b*a)) (hg : ∃ c d, Jet g c d) :
    Jet g ((1-x)/(1-y)*a) ((b-increment x y)*((1-x)/(1-y)*a)) := by
  obtain ⟨c, d, h⟩ := hg
  obtain ⟨e, d'⟩ := (he ▸ (jet_line x).mul hf : Jet (line y * g) _ _).unique ((jet_line y).mul h)
  have ee : (1-x)/(1-y)*a = c := by
    rw [div_mul_eq_mul_div, e, mul_div_cancel_left₀ _ hy.sub.ne']
  rw [increment_eq hx hy, ee, add_right_inj, mul_right_inj' hy.sub.ne'] at d'
  simpa only [ee, d'] using h

theorem Param.advance (h : Param q u) (hf : Jet (sampled (weight q u) q m) a (b*a)) :
    Jet (sampled (weight q u) q (m+1)) (factor q u m * a)
      ((b-change q u m)*(factor q u m*a)) := by
  obtain ⟨c, d, _, hg⟩ := h.jet_exists (m+1)
  exact Moments.advance (h.param.scale h.grid m) (h.grid.scale h.grid m)
    (h.sample_equation m) hf ⟨c, d, hg⟩

end MirrorPeriods.Moments
