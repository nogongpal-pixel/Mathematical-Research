import Posture.EqualVolume.DegreeTwo
import K3.Transfer

open Posture MeasureTheory Filter
noncomputable section
namespace K3

local instance : Fact (3 ≤ Fintype.card (Fin 4)) := ⟨by decide⟩

abbrev Boundary := SimplexBoundary (Fin 4)
abbrev Point (k : ℕ) := Site (Fin 4) k
abbrev μ := uniformMeasure (Fin 4)

def degree (n : ℕ) := 2 * (n + 1)
def scale (n : ℕ) : ℝ := degree n
instance (n : ℕ) : NeZero (degree n) := ⟨Nat.mul_ne_zero (by decide) (Nat.succ_ne_zero _)⟩

def mid (n : ℕ) : Point (degree n) :=
  Site.mk ![n+1,n+1,0,0] (mem_sites.mpr ⟨by simp [Fin.sum_univ_succ, degree, two_mul], ⟨2,rfl⟩⟩)

def weight {k : ℕ} (α : Point k) : ℝ := eqVolWeights μ α / k

def atMid (n : ℕ) : ℝ := weight (mid n)

def cell {k : ℕ} (v : Point k → ℝ) (α : Point k) : Set Boundary :=
  {y | ∀ β, cost α y / k + v α ≤ cost β y / k + v β}

theorem card_points (k : ℕ) [NeZero k] : Fintype.card (Point k) = 2*k^2+2 := by
  rw [Site.card_eq, card_sites, Fintype.card_fin]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
  change (t+4).choose 3 - t.choose 3 = 2*(t+1)^2 + 2
  rw [Nat.choose_succ_succ _ 2, Nat.choose_succ_succ _ 2, Nat.choose_succ_succ _ 2, Nat.choose_succ_succ _ 2]
  simp only [← Nat.add_assoc, Nat.add_sub_cancel]
  have h := Nat.add_one_mul_choose_eq t 1
  have ht := Nat.choose_succ_succ t 1
  simp only [Nat.choose_one_right, Nat.reduceAdd] at h ht
  simp only [Nat.choose_succ_succ _ 1, Nat.choose_one_right]
  nlinarith only [h, ht]

theorem cell_unscale {k : ℕ} [NeZero k] (f : Point k → ℝ) (α : Point k) :
    cell (fun β => f β / k) α = lagCell f α := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  ext y
  simp only [cell, Set.mem_ofPred_eq, mem_lagCell, wcost_apply, ← add_div,
    div_le_div_iff_of_pos_right hk]

theorem cell_scale {k : ℕ} [NeZero k] (v : Point k → ℝ) (α : Point k) :
    cell v α = lagCell (fun β => v β * k) α := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  simpa only [mul_div_cancel_right₀ _ hk] using cell_unscale (fun β => v β * k) α

/-- Uniform probability measure, with the minimum fixed at zero. -/
def Normalized {k : ℕ} (v : Point k → ℝ) : Prop :=
  (∀ α, μ.real (cell v α) = 1 / Fintype.card (Point k)) ∧
  (∀ α, 0 ≤ v α) ∧ ∃ α, v α = 0

theorem weight_spec (k : ℕ) [NeZero k] : Normalized (weight (k := k)) := by
  obtain ⟨hv, hp, α, hα⟩ := eqVolWeights_spec (ν := μ) (k := k)
  refine ⟨fun β => ?_, fun β => div_nonneg (hp β) (Nat.cast_nonneg _), α, ?_⟩
  · unfold weight
    rw [cell_unscale, hv β, probReal_univ]
  · simp [weight, hα]

theorem weight_unique {k : ℕ} [NeZero k] {v : Point k → ℝ} (hv : Normalized v) :
    v = weight := by
  have he : IsEqualVolume μ (fun β => v β * k) := fun α => by
    rw [← cell_scale, hv.1, probReal_univ]
  obtain ⟨t, ht⟩ := he.exists_eq_eqVolWeights_add
  obtain ⟨α, ha⟩ := hv.2.2
  have heq := eq_of_eq_add_const_of_min ht (eqVolWeights_spec (ν := μ) (k := k)).2
    ⟨fun β => mul_nonneg (hv.2.1 β) (Nat.cast_nonneg _), α, by simp [ha]⟩
  funext β
  exact (eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne k) : (k : ℝ) ≠ 0)).mpr (congrFun heq β)

theorem weight_symmetric {k : ℕ} : Site.IsSymmetric (weight (k := k)) :=
  fun σ α => congrArg (· / (k : ℝ)) (isSymmetric_eqVolWeights (ν := μ) σ α)

theorem weight_volume {k : ℕ} [NeZero k] (α : Point k) :
    μ.real (cell weight α) = 1 / (2 * (k : ℝ)^2 + 2) := by
  simpa only [card_points, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    using (weight_spec k).1 α

theorem scale_pos (n : ℕ) : 0 < scale n := Nat.cast_pos.mpr (NeZero.pos (degree n))

theorem scale_tendsto : Tendsto scale atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (show Tendsto degree atTop atTop from
    tendsto_atTop_mono (fun n => show id n ≤ degree n by unfold degree id; omega) tendsto_id)

theorem mid_cost (n : ℕ) (y : Boundary) :
    cost (mid n) y / scale n = y 0 + y 1 := by
  rw [div_eq_iff (scale_pos n).ne', cost_apply]
  simp [Fin.sum_univ_succ, scale, degree]
  change 2 * (((n+1 : ℕ) : ℝ) * y 0 + (((n+1 : ℕ) : ℝ) * y 1 +
    ((↑(0:ℕ) : ℝ) * y 2 + (↑(0:ℕ) : ℝ) * y 3))) = _
  push_cast
  ring

theorem degree_two_mid : atMid 0 = 0 :=
  div_eq_zero_iff.mpr (Or.inl (eqVolWeights_two_eq_zero (ν := μ) (α := mid 0)
    (by intro i; fin_cases i <;> decide)))

theorem degree_two_vertex {α : Point 2} {i : Fin 4} (ha : α i = 2) :
    weight α = 1/3 - Real.sqrt 10/15 := by
  unfold weight
  rw [eqVolWeights_uniformMeasure_two_of_card_eq_four (Fintype.card_fin 4) ha, Nat.cast_ofNat]
  ring

/-- The mass balance needed in the comparison. -/
def NoTies {k : ℕ} (v : Point k → ℝ) : Prop :=
  Laguerre.NullTies μ cost (fun α => v α * k)

theorem cell_sum {k : ℕ} [NeZero k] {v : Point k → ℝ} (ht : NoTies v) :
    ∑ α, μ.real (cell v α) = 1 := by
  simp only [cell_scale]
  rw [← probReal_univ (μ := μ)]
  exact Laguerre.sum_cellVolumes_of_nullTies continuous_cost ht

theorem weight_sum (k : ℕ) [NeZero k] : ∑ α : Point k, μ.real (cell weight α) = 1 := by
  unfold weight
  simp only [cell_unscale]
  rw [← probReal_univ (μ := μ)]
  exact Laguerre.sum_cellVolumes_of_nullTies continuous_cost
    (isEqualVolume_eqVolWeights (ν := μ) (k := k)).nullTies

/-- Area units of the manuscript. The probability measure of Posture has mass 1. -/
def residual {k : ℕ} (v : Point k → ℝ) (α : Point k) : ℝ :=
  2 * (μ.real (cell v α) - μ.real (cell weight α))

theorem total_residual {k t : ℕ} [NeZero k] {v : Point k → ℝ}
    (ht : NoTies v) (label : Fin t ≃ Point k) :
    ∑ i, residual v (label i) = 0 := by
  rw [Equiv.sum_comp label (residual v)]
  simp only [residual, ← Finset.mul_sum, Finset.sum_sub_distrib, cell_sum ht, weight_sum,
    sub_self, mul_zero]

theorem weight_zero {k : ℕ} [NeZero k] {α : Point k} :
    weight α = 0 ↔ α.IsMostBalanced := by
  simp only [weight, div_eq_zero_iff, Nat.cast_eq_zero, NeZero.ne k, or_false,
    eqVolWeights_eq_zero_iff]

theorem atMid_pos {n : ℕ} (hn : 0 < n) : 0 < atMid n := by
  apply lt_of_le_of_ne ((weight_spec _).2.1 (mid n))
  intro he
  obtain ⟨j, hj, hb⟩ := weight_zero.mp he.symm
  have hj0 : (0 : Fin 4) ≠ j := fun e => Nat.succ_ne_zero n
    (show mid n 0 = 0 by rw [e, hj])
  by_cases h : (2 : Fin 4) = j
  · exact (Nat.not_succ_le_self 1) ((Nat.succ_le_succ hn).trans
      (show n+1 ≤ 0+1 from hb 0 3 hj0 (by rw [← h]; decide)))
  · exact (Nat.not_succ_le_self 1) ((Nat.succ_le_succ hn).trans
      (show n+1 ≤ 0+1 from hb 0 2 hj0 h))

end K3
