module

public import MirrorPeriods.Moments.SeriesLimits
public import MirrorPeriods.Moments.Approximation

/-!
# Continuity and uniqueness for the logarithmic derivative equation
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

open PowerSeries PowerSeries.WithPiTopology Filter
open scoped Topology

variable {ι : Type*} {l : Filter ι} {A B : ι → PS} {a b : PS}

structure Solves (a b : PS) : Prop where
  norm : constantCoeff a = 1
  zero : constantCoeff b = 0
  eq : θ a = b * a

theorem solves_exp (hh : constantCoeff b = 0) : Solves (exponential b) (θ b) := by
  exact ⟨const_exp b hh, by simp [θ], (θ_exp b hh).trans (mul_comm _ _)⟩

theorem Solves.coefficient (h : Solves a b) {n : ℕ} (hn : 0 < n) :
    coeff n a = lower n a b / n := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr hn.ne'), ← coeff_θ, h.eq, mul_comm, coeff_product,
    h.zero, mul_zero, add_zero]

theorem lim_solution (h : Solves a b) (he : ∀ᶠ i in l, Solves (A i) (B i))
    (hb : Tendsto B l (𝓝 b)) : Tendsto A l (𝓝 a) := by
  rw [tendsto_iff_coeff_tendsto]
  intro n
  induction n using Nat.strong_induction_on with | h n ih =>
  rcases n.eq_zero_or_pos with rfl | hn
  · simp only [coeff_zero_eq_constantCoeff_apply, h.norm]
    exact tendsto_const_nhds.congr' (he.mono fun _ hi => hi.norm.symm)
  rw [h.coefficient hn]
  exact ((lim_lower hb ih).div_const (n:ℝ)).congr' (he.mono fun _ hi => (hi.coefficient hn).symm)

theorem Solves.unique {c : PS} (h : Solves a b) (hc : Solves c b) : c = a := by
  exact tendsto_nhds_unique (l := (atTop : Filter ℕ))
    (tendsto_const_nhds (x := c))
    (lim_solution h (Eventually.of_forall fun _ => hc) tendsto_const_nhds)

end MirrorPeriods.Moments
