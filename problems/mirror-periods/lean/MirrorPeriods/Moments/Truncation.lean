module

public import MirrorPeriods.Moments.GridLimit
public import Mathlib.Order.Filter.Curry

/-!
# First remove the truncation and then let the grid spacing tend to zero
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

open PowerSeries PowerSeries.WithPiTopology Filter
open scoped Topology

variable {ι : Type*} {l : Filter ι} {A B : ι → PS} {a b : PS}

def TruncatedLimit (q : ℝ) (a : PS) : Prop :=
  ∃ W : ℕ → PS, Tendsto W atTop (𝓝 a) ∧ ∀ n, Spectral q (W n)

theorem lim_mixed (q : ℝ) (ha : Tendsto A l (𝓝 a)) (hb : Tendsto B l (𝓝 b))
    (hne : constantCoeff a ≠ 0) :
    Tendsto (fun i => mixed q (A i) (B i)) l (𝓝 (mixed q a b)) := by
  exact tendsto_const_nhds.mul
    ((lim_C ((lim_const hb).div (lim_const ha) hne)).sub (lim_division hb ha hne))

theorem TruncatedLimit.mk_grid {q : ℝ} {p : ℕ → ℝ} (hq : Inside q) (hp : Ratios p)
    (ha : Tendsto (fun n => transform p n q 1) atTop (𝓝 a))
    (hb : Tendsto (fun n => transform p n q height) atTop (𝓝 b))
    (hne : constantCoeff a ≠ 0) : TruncatedLimit q (mixed q a b) := by
  exact ⟨fun n => mixed q (transform p n q 1) (transform p n q height),
    lim_mixed q ha hb hne, spectral hp hq⟩

variable {q : ι → ℝ} {W : ι → ℕ → PS}

theorem iterated (ha : Tendsto A l (𝓝 a)) (hw : ∀ᶠ i in l, Tendsto (W i) atTop (𝓝 (A i))) :
    Tendsto (fun x : ι × ℕ => W x.1 x.2) (l.curry atTop) (𝓝 a) := by
  refine tendsto_def.mpr fun s hs => mem_curry_iff.mpr ?_
  obtain ⟨t, ht, ho, ha'⟩ := mem_nhds_iff.mp hs
  exact (hw.and (ha.eventually (ho.eventually_mem ha'))).mono fun i hi =>
    hi.1.eventually (mem_of_superset (ho.mem_nhds hi.2) ht)

theorem iterated_neBot (l : Filter ι) [l.NeBot] : (l.curry (atTop : Filter ℕ)).NeBot := by
  refine ⟨fun h => ?_⟩
  have he : ∀ᶠ _ in l.curry (atTop : Filter ℕ), False := by simp [h]
  exact (eventually_curry_iff.mp he).exists.elim fun _ hh => hh.exists.elim fun _ => id

theorem truncated_limit [l.NeBot] (hq : Tendsto q l (𝓝 1)) (ha : Tendsto A l (𝓝 a))
    (he : ∀ᶠ i in l, Inside (q i) ∧ TruncatedLimit (q i) (A i)) (h0 : constantCoeff a = 0) :
    Hausdorff (exponential a) := by
  have hW : ∀ i, ∃ w : ℕ → PS, TruncatedLimit (q i) (A i) →
      Tendsto w atTop (𝓝 (A i)) ∧ ∀ n, Spectral (q i) (w n) := by
    exact fun i => Classical.byCases
      (fun (h : TruncatedLimit (q i) (A i)) => h.elim fun w hw => ⟨w, fun _ => hw⟩)
      (fun hn => ⟨0, fun h => (hn h).elim⟩)
  obtain ⟨w, hw⟩ := Classical.skolem.mp hW
  have := iterated_neBot l
  refine grid_limit (hq.comp (tendsto_fst.mono_left curry_le_prod))
    (iterated ha (W := w) (he.mono fun i hi => (hw i hi.2).1)) ?_ h0
  exact eventually_curry_iff.mpr (he.mono fun i hi =>
    Eventually.of_forall fun n => ⟨hi.1, (hw i hi.2).2 n⟩)

end MirrorPeriods.Moments
