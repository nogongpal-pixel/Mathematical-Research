module

public import MirrorPeriods.SunsetExtra.LogSeries

/-!
# Consistent asymptotic expansions in inverse dimension
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Finset Asymptotics

def invDim (n : ℕ) := (n:ℝ)⁻¹

/-- Agreement through degree `k - 1`, with an order-`k` remainder. -/
def Matches (f : ℕ → ℝ) (k : ℕ) (c : ℕ → ℝ) :=
  (fun n => f n - ∑ m ∈ range k, invDim n ^ m * c m) =O[atTop] fun n => invDim n ^ k

variable {f c d : ℕ → ℝ} {k : ℕ}

theorem invDim_nonneg (n : ℕ) : 0 ≤ invDim n := inv_nonneg.mpr (Nat.cast_nonneg _)

theorem invDim_tendsto : Tendsto invDim atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

theorem invDim_drop (k : ℕ) :
    (fun n => invDim n ^ (k+1)) =o[atTop] fun n => invDim n ^ k :=
  (isLittleO_pow_pow (Nat.lt_succ_self k)).comp_tendsto invDim_tendsto

theorem Matches.drop (h : Matches f (k+1) c) : Matches f k c := by
  unfold Matches at h ⊢
  have h' := h.trans (invDim_drop k).isBigO
  apply (h'.add ((isBigO_refl (fun n => invDim n ^ k) atTop).const_mul_left (c k))).congr_left
  intro n
  rw [sum_range_succ]
  ring

theorem Matches.mono (h : Matches f k c) {j : ℕ} (hj : j ≤ k) : Matches f j c := by
  induction hj with
  | refl => exact h
  | step _ ih => exact ih h.drop

private theorem coefficient_zero {x : ℝ}
    (h : (fun n => invDim n ^ k * x) =O[atTop] fun n => invDim n ^ (k+1)) :
    x = 0 := by
  have ht := (h.trans_isLittleO (invDim_drop k)).tendsto_div_nhds_zero
  apply tendsto_nhds_unique (tendsto_const_nhds (f := (atTop : Filter ℕ)))
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : invDim n ≠ 0 := (inv_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ hp)

theorem Matches.unique (hc : Matches f k c) (hd : Matches f k d) :
    ∀ i < k, c i = d i := by
  induction k with
  | zero => exact fun _ hi => False.elim (Nat.not_lt_zero _ hi)
  | succ k ih =>
    have h := ih hc.drop hd.drop
    intro i hi
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|hi'
    · apply sub_eq_zero.mp
      apply coefficient_zero (k := i)
      unfold Matches at hc hd
      apply (hd.sub hc).congr_left
      intro n
      have he : ∑ m ∈ range i, invDim n ^ m * c m = ∑ m ∈ range i, invDim n ^ m * d m :=
        sum_congr rfl fun m hm => by rw [h m (mem_range.mp hm)]
      rw [sum_range_succ,sum_range_succ,he]
      ring
    exact h i hi'

theorem matches_all (h : ∀ k, ∃ c, Matches f k c) : ∃ c, ∀ k, Matches f k c := by
  choose C hC using h
  refine ⟨fun i => C (i+1) i,fun k => ?_⟩
  apply IsBigO.congr_left (show Matches f k (C k) from hC k)
  intro n
  congr 1
  apply sum_congr rfl
  intro m hm
  rw [((hC k).mono (Nat.succ_le_of_lt (mem_range.mp hm))).unique (hC (m+1)) m (Nat.lt_succ_self _)]

theorem matches_of_analytic {F : ℝ → ℝ} (ha : AnalyticAt ℝ F 0)
    (h : (fun n => f n - F (invDim n)) =O[atTop] fun n => invDim n ^ k) :
    ∃ c, Matches f k c := by
  obtain ⟨p,hp⟩ := ha
  refine ⟨p.coeff,?_⟩
  have ht := (hp.isBigO_sub_partialSum_pow k).comp_tendsto invDim_tendsto
  simp only [Function.comp_def,zero_add,Real.norm_of_nonneg (invDim_nonneg _),
    FormalMultilinearSeries.partialSum,FormalMultilinearSeries.apply_eq_pow_smul_coeff,
    smul_eq_mul] at ht
  apply (h.add ht).congr_left
  intro n
  ring

theorem mul_bounded {g : ℕ → ℝ} {a : ℝ} (hf : Tendsto f atTop (𝓝 a))
    (hg : g =O[atTop] fun n => invDim n ^ k) :
    (fun n => f n * g n) =O[atTop] fun n => invDim n ^ k := by
  simpa only [one_mul] using (hf.isBigO_one ℝ).mul hg

theorem exp_remainder {g : ℕ → ℝ} (hk : 0 < k) (hg : Tendsto g atTop (𝓝 0))
    (h : (fun n => f n - g n) =O[atTop] fun n => invDim n ^ k) :
    (fun n => Real.exp (f n) - Real.exp (g n)) =O[atTop] fun n => invDim n ^ k := by
  have ht : Tendsto (fun n => f n - g n) atTop (𝓝 0) :=
    h.trans_tendsto (by simpa only [zero_pow hk.ne'] using invDim_tendsto.pow k)
  have he := (Real.exp_sub_sum_range_isBigO_pow 1).comp_tendsto ht
  simp only [Function.comp_def,range_one,sum_singleton,pow_zero,Nat.factorial_zero,
    Nat.cast_one,div_one,pow_one] at he
  apply (mul_bounded hg.rexp (he.trans h)).congr_left
  intro n
  rw [Real.exp_sub,mul_sub,mul_div_cancel₀ _ (Real.exp_ne_zero _),mul_one]

end MirrorPeriods.Sunset
