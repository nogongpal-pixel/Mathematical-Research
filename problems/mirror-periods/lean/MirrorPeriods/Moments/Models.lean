module

public import MirrorPeriods.Moments.Normalize

/-!
# Every q-hypergeometric quotient with complementary partners is a truncation limit
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

open PowerSeries PowerSeries.WithPiTopology Filter
open scoped Topology

variable {p F H : ℕ → ℝ} {q u v a b : ℝ} {s : List ℝ}

def qLog (q : ℝ) (s : List ℝ) :=
  quotient (prodAt (qPoch q) s) (fun m => (1-q)*sumAt (qHarm q) s m)

theorem jet_partial {m : ℕ} (h : Jet (sampled p q m) a b) :
    Tendsto (fun n => coeff m (transform p n q 1)) atTop (𝓝 a) ∧
    Tendsto (fun n => coeff m (transform p n q height)) atTop (𝓝 b) := by
  constructor
  · simpa only [coeff_transform, Pi.one_apply, mul_one, coeff_sampled]
      using! (HasSum.tendsto_sum_nat h.val).comp (tendsto_add_atTop_nat 1)
  simpa only [coeff_transform, height, coeff_θ, coeff_sampled, mul_comm, mul_left_comm, mul_assoc]
    using! (HasSum.tendsto_sum_nat h.slope).comp (tendsto_add_atTop_nat 1)

theorem Law.limit (hq : Inside q) (hp : Ratios p) (h : Law q p F H) :
    TruncatedLimit q (quotient F (fun m => (1-q)*H m)) := by
  obtain ⟨hf, hh, a, b, ha, he⟩ := h
  rw [← normalization ha hf hh b]
  refine TruncatedLimit.mk_grid hq hp ?_ ?_ (by simp [raw, hf, ha.ne'])
  · exact (tendsto_iff_coeff_tendsto ℝ _ _ _).mpr fun m => by
      simpa only [raw, coeff_mk] using (jet_partial (he m)).1
  exact (tendsto_iff_coeff_tendsto ℝ _ _ _).mpr fun m => by
    simpa only [weightedRaw, coeff_mk] using (jet_partial (he m)).2

theorem Partners.model (h : Partners q u v) (hs : ∀ c ∈ s, Param q c ∧ c ≤ u) :
    TruncatedLimit q (qLog q (s ++ [u,v])) := by
  obtain ⟨p, hr, hl⟩ := h.many hs
  exact hl.limit h.first.grid hr.ratios

end MirrorPeriods.Moments
