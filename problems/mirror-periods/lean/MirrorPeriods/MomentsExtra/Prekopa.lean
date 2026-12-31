module

public import MirrorPeriods.MomentsExtra.Riemann
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# One-dimensional Prékopa–Leindler by monotone transport
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Moments

open Finset PowerSeries Filter
open scoped Topology
open MeasureTheory Set


structure Density (f : ℝ → ℝ) : Prop where
  pos : ∀ x, 0 < f x
  cont : Continuous f
  int : Integrable f

def total (f : ℝ → ℝ) := ∫ x, f x

def flow (f : ℝ → ℝ) (x : ℝ) :=
  ((∫ t in Iic (0:ℝ), f t) + ∫ t in (0:ℝ)..x, f t) / total f

variable {f g h : ℝ → ℝ}

theorem Density.total_pos (hf : Density f) : 0 < total f :=
  integral_pos_of_integrable_nonneg_nonzero hf.cont hf.int (fun _ => (hf.pos _).le) (hf.pos 0).ne'

theorem Density.flow_deriv (hf : Density f) (x : ℝ) :
    HasDerivAt (flow f) (f x / total f) x := by
  have h := intervalIntegral.integral_hasDerivAt_right
    (hf.cont.intervalIntegrable 0 x) (hf.cont.stronglyMeasurableAtFilter _ _) hf.cont.continuousAt
  exact (h.const_add _).div_const _

theorem Density.flow_left (hf : Density f) : Tendsto (flow f) atBot (𝓝 0) := by
  have h := intervalIntegral_tendsto_integral_Iic 0 hf.int.integrableOn tendsto_id
  have hh := ((h.const_sub (∫ t in Iic (0:ℝ), f t)).div_const (total f))
  simpa only [sub_self, zero_div, id_eq, intervalIntegral.integral_symm 0, sub_eq_add_neg,
    neg_neg]
    using! hh

theorem Density.flow_right (hf : Density f) : Tendsto (flow f) atTop (𝓝 1) := by
  have h := intervalIntegral_tendsto_integral_Ioi 0 hf.int.integrableOn tendsto_id
  have hh := (h.const_add (∫ t in Iic (0:ℝ), f t)).div_const (total f)
  have ht : (∫ t in Iic (0:ℝ), f t) + (∫ t in Ioi (0:ℝ), f t) = total f := by
    simpa only [compl_Iic] using! integral_add_compl (s := Iic (0:ℝ)) measurableSet_Iic hf.int
  simpa only [ht, div_self hf.total_pos.ne', id_eq] using! hh

theorem Density.flow_mono (hf : Density f) : StrictMono (flow f) :=
  strictMono_of_deriv_pos fun x =>
    (div_pos (hf.pos x) hf.total_pos).trans_eq (hf.flow_deriv x).deriv.symm

theorem Density.flow_bounds (hf : Density f) (x : ℝ) : flow f x ∈ Ioo (0:ℝ) 1 :=
  ⟨(hf.flow_mono.monotone.le_of_tendsto hf.flow_left (x-1)).trans_lt
      (hf.flow_mono (sub_lt_self _ one_pos)),
    (hf.flow_mono (lt_add_one x)).trans_le
      (hf.flow_mono.monotone.ge_of_tendsto hf.flow_right _)⟩

theorem Density.range_flow (hf : Density f) : Set.range (flow f) = Ioo (0:ℝ) 1 := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr hf.flow_bounds) ?_
  intro x hx
  obtain ⟨a, ha⟩ := (hf.flow_left.eventually (gt_mem_nhds hx.1)).exists
  obtain ⟨b, hb⟩ := (hf.flow_right.eventually (lt_mem_nhds hx.2)).exists
  exact intermediate_value_univ a b
    (continuous_iff_continuousAt.mpr (fun _ => (hf.flow_deriv _).continuousAt)) ⟨ha.le, hb.le⟩

def quantile (f : ℝ → ℝ) := Function.invFun (flow f)

theorem Density.quantile_deriv (hf : Density f) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (quantile f) (f (quantile f y) / total f)⁻¹ y := by
  have hi : ∀ᶠ t in 𝓝 y, flow f (quantile f t) = t := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
    exact Function.invFun_eq (hf.range_flow.symm ▸ ht : t ∈ Set.range (flow f))
  refine HasDerivAt.of_local_left_inverse ?_ (hf.flow_deriv _)
    (div_pos (hf.pos _) hf.total_pos).ne' hi
  have hc : (Set.range (flow f)).OrdConnected := hf.range_flow.symm ▸ ordConnected_Ioo
  rw [ContinuousAt, (hf.flow_mono.isEmbedding_of_ordConnected hc).tendsto_nhds_iff, hi.self_of_nhds]
  exact tendsto_id.congr' (hi.mono fun _ h => h.symm)

def transport (f g : ℝ → ℝ) (x : ℝ) := quantile g (flow f x)

theorem Density.transport_deriv (hf : Density f) (hg : Density g) (x : ℝ) :
    HasDerivAt (transport f g) ((g (transport f g x) / total g)⁻¹ * (f x / total f)) x :=
  (hg.quantile_deriv (hf.flow_bounds x)).comp x (hf.flow_deriv x)

private theorem harmonic_gap {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (h : u*v < w^2) : 0 < w * ((1 + v⁻¹*u) / 2) - u := by
  rw [sub_pos]
  field_simp
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  have hb : 4 * (u*v) ≤ (v+u)^2 := by nlinarith only [sq_nonneg (u-v)]
  nlinarith only [mul_lt_mul_of_pos_right h (show 0 < (v+u)^2 by positivity),
    mul_le_mul_of_nonneg_left hb (mul_pos hu hv).le]

private theorem flow_comparison (hf : Density f) (hg : Density g) (hh : Density h)
    (hm : ∀ x y, f x * g y ≤ h ((x+y)/2)^2) (hs : total h ^ 2 < total f * total g) :
    StrictMono fun x => flow h ((x + transport f g x)/2) - flow f x := by
  refine strictMono_of_deriv_pos fun x => ?_
  have hd := ((hh.flow_deriv ((x + transport f g x)/2)).comp x
    (((hasDerivAt_id' x).add (hf.transport_deriv hg x)).div_const 2)).sub (hf.flow_deriv x)
  refine lt_of_lt_of_eq ?_ hd.deriv.symm
  refine harmonic_gap (div_pos (hf.pos _) hf.total_pos)
    (div_pos (hg.pos _) hg.total_pos) (div_pos (hh.pos _) hh.total_pos) ?_
  rw [div_mul_div_comm, div_pow]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (hm x (transport f g x))
    (mul_pos hf.total_pos hg.total_pos).le)
    (div_lt_div_of_pos_left (pow_pos (hh.pos _) _) (pow_pos hh.total_pos _) hs)

/-- The midpoint form of Prékopa–Leindler for positive continuous densities on ℝ. -/
theorem prekopa_mid (hf : Density f) (hg : Density g) (hh : Density h)
    (hm : ∀ x y, f x * g y ≤ h ((x+y)/2)^2) : total f * total g ≤ total h ^ 2 := by
  by_contra! hs
  have hcomp := flow_comparison hf hg hh hm hs
  have hneg : 0 ≤ flow h ((0 + transport f g 0)/2) - flow f 0 := by
    refine le_of_tendsto (show Tendsto (fun x => 0 - flow f x) atBot (𝓝 0) by
      simpa using hf.flow_left.const_sub 0) ?_
    filter_upwards [eventually_le_atBot (0:ℝ)] with x hx
    exact (sub_le_sub_right (hh.flow_bounds _).1.le (flow f x)).trans
      (hcomp.monotone hx)
  have hpos := hneg.trans_lt (hcomp (show (0:ℝ) < 1 from zero_lt_one))
  refine hpos.not_ge (ge_of_tendsto (show Tendsto (fun x => 1 - flow f x) atTop (𝓝 0) by
    simpa using hf.flow_right.const_sub 1) ?_)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  exact (hcomp.monotone hx).trans (sub_le_sub_right (hh.flow_bounds _).2.le (flow f x))

end MirrorPeriods.Moments
