module

public import MirrorPeriods.Moments.Models

/-!
# One-sided deformation of a complementary pair
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

open Filter PowerSeries PowerSeries.WithPiTopology
open scoped Topology

abbrev fromBelow : Filter ℝ := 𝓝[<] (1:ℝ)

def deform (a q : ℝ) := 1 - a*(1-q)
def partner (a q : ℝ) := q / deform a q

def Direction (u : ℝ → ℝ) (a : ℝ) :=
  Tendsto (fun q => (1-u q)/(1-q)) fromBelow (𝓝 a)

variable {q a c : ℝ}

theorem grid_near : ∀ᶠ q in fromBelow, Inside q := by
  exact (show ∀ᶠ q in fromBelow, q ∈ Set.Ioo (0:ℝ) 1 from Ioo_mem_nhdsLT zero_lt_one).mono
    fun _ h => ⟨h.1, h.2⟩

theorem grid_tendsto : Tendsto (fun q => q) fromBelow (𝓝 1) := by
  exact tendsto_id.mono_left nhdsWithin_le_nhds

theorem Inside.deform_param (hq : Inside q) (ha : Inside a) :
    Param q (deform a q) := by
  have hl : q < deform a q := lt_sub_comm.mpr (mul_lt_of_lt_one_left hq.sub ha.lt)
  exact ⟨hq, ⟨hq.pos.trans hl, sub_lt_self _ (mul_pos ha.pos hq.sub)⟩, hl⟩

theorem Inside.partners (hq : Inside q) (ha : Inside a) :
    Partners q (deform a q) (partner a q) := by
  have hp := hq.deform_param ha
  exact ⟨hp, ⟨hq, ⟨div_pos hq.pos hp.param.pos, (div_lt_one hp.param.pos).mpr hp.gt⟩,
    (lt_div_iff₀ hp.param.pos).mpr (mul_lt_of_lt_one_right hq.pos hp.param.lt)⟩,
    mul_div_cancel₀ _ hp.param.pos.ne'⟩

theorem deform_le (hq : Inside q) (hac : a ≤ c) : deform c q ≤ deform a q :=
  sub_le_sub_left (mul_le_mul_of_nonneg_right hac hq.sub.le) _

theorem dir_self : Direction (fun q => q) 1 := by
  exact tendsto_const_nhds.congr' (grid_near.mono fun _ h => (div_self h.sub.ne').symm)
theorem dir_deform (a : ℝ) : Direction (deform a) a := by
  exact tendsto_const_nhds.congr' (grid_near.mono fun q hq => by
    simp only [deform, sub_sub_cancel, mul_div_cancel_right₀ _ hq.sub.ne'])

theorem dir_partner (ha : Inside a) : Direction (partner a) (1-a) := by
  have hd : Tendsto (deform a) fromBelow (𝓝 1) := by
    simpa using! ((grid_tendsto.const_sub 1).const_mul a).const_sub 1
  have hh := (tendsto_const_nhds (x := 1-a)).div hd one_ne_zero
  rw [div_one] at hh
  refine hh.congr' (grid_near.mono fun q hq => ?_)
  change (1-a)/deform a q = (1-q/deform a q)/(1-q)
  field_simp [(hq.deform_param ha).param.pos.ne', hq.sub.ne']
  rw [deform, sub_mul, one_mul, sub_right_comm 1 q]

end MirrorPeriods.Moments
