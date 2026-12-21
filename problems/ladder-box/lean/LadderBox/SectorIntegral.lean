import LadderBox.Holomorphic
import LadderBox.GapBudget
import LadderBox.ActiveRadius
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Holomorphic sector corrections in the actual ladder variables -/

open MeasureTheory Filter Asymptotics Finset
open scoped Topology
noncomputable section

namespace LadderBox

variable {ι κ : Type*} [Fintype κ] (S : Finset ι)
    (β : κ → ℝ) (rate : ι → ℝ)

theorem measurable_activeWeight (q : ℂ) : Measurable (activeWeight S β rate q) := by
  unfold activeWeight shiftedGamma
  fun_prop

theorem differentiable_activeWeight (w : (κ → ℝ) × (ι → ℝ)) :
    Differentiable ℂ (fun q => activeWeight S β rate q w) := by
  unfold activeWeight shiftedGamma
  fun_prop

namespace OrderedGaps
variable {n k p : ℕ}

abbrev Domain (n : ℕ) := (Option (Fin n) → ℝ) × (Gap n → ℝ)

def bareWeight (x : ℝ) (t : Option (Fin n) → ℝ) : Source n → ℝ
  | .base => t none / x
  | .u i | .v i | .uv i => t (some i)

def faceRatio (k p : ℕ) (x : ℝ) (w : Domain n) (i : Fin n) (J : Finset (Gap n)) : ℝ :=
  ∑ s ∈ sources i, (bareWeight x w.1 s / bareWeight x w.1 (mainTerm k p i)) *
    gapMonomial w.2 J (support k p i s)

theorem bareWeight_measurable (x : ℝ) (s : Source n) :
    Measurable (fun w : Domain n => bareWeight x w.1 s) := by
  cases s <;> simp only [bareWeight] <;> fun_prop

theorem faceRatio_measurable (k p : ℕ) (x : ℝ) (i : Fin n) (J : Finset (Gap n)) :
    Measurable (fun w : Domain n => faceRatio k p x w i J) :=
  Finset.measurable_sum _ fun s _ =>
    ((bareWeight_measurable x s).div (bareWeight_measurable x (mainTerm k p i))).mul
      (Finset.measurable_prod _ fun j _ => by split <;> fun_prop)

variable {x : ℝ} (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x)

theorem bareWeight_eq {t : Option (Fin n) → ℝ} (ht : ∀ i, 0 < t i) (s : Source n) :
    bareWeight x t s = (Sector.ofGamma hkp hpn hx ht).weight s := by
  cases s <;> rfl

theorem faceRatio_eq {w : Domain n} (ht : ∀ i, 0 < w.1 i) (i : Fin n) (J : Finset (Gap n)) :
    faceRatio k p x w i J = ((Sector.ofGamma hkp hpn hx ht).poly i).eval w.2 J := by
  simp only [faceRatio, Sector.eval_eq, bareWeight_eq hkp hpn hx ht, Sector.normalized, Sector.ofGamma]

/-- Integral over all gamma coordinates and over the active unit cube.
Inactive coordinates are integrated against unit Lebesgue mass. -/
def faceIntegral (k p : ℕ) (x : ℝ) (β : Option (Fin n) → ℝ) (rate : Gap n → ℝ)
    (S : Finset (Gap n)) : ℂ → ℂ :=
  activeIntegral (ladderMeasure (Option (Fin n)) (Gap n)) S
    (activeWeight S β rate) (faceRatio k p x)

include hkp hpn hx in
/-- No integration or majorization hypotheses remain on an active face. -/
theorem analytic_faceIntegral (β : Option (Fin n) → ℝ) (rate : Gap n → ℝ)
    {S : Finset (Gap n)} (hS : S.Nonempty) :
    AnalyticAt ℂ (faceIntegral k p x β rate S) 0 := by
  obtain ⟨R, η, hR, hη, he, B, hb, hu⟩ :=
    activeWeight_exists hS β rate n (budgetConstant hkp hpn hx)
  refine analytic_activeIntegral hS (measurable_activeWeight S β rate)
    (differentiable_activeWeight S β rate) (faceRatio_measurable k p x)
    hR hη he hb (hu.mono fun w h => ?_)
  let r := Sector.ofGamma hkp hpn hx h.1
  have hy : ∀ j, 0 ≤ w.2 j ∧ w.2 j ≤ 1 := fun j => ⟨(h.2.1 j).1.le, (h.2.1 j).2.le⟩
  have hface : ∀ i J, faceRatio k p x w i J = (r.poly i).eval w.2 J :=
    faceRatio_eq hkp hpn hx h.1
  exact ⟨w.2, r.budget, r.budget_pos.le, fun j _ => (hy j).1,
    fun i J _ => by simpa only [hface] using (r.poly i).eval_bounds hy (r.coeff_le_budget i) J,
    fun i j _ J _ => by simpa only [hface] using (r.poly i).eval_insert hy (r.coeff_le_budget i) J j,
    h.2.2 _ r.budget_pos.le (gamma_budget_le hkp hpn hx h.1)⟩

theorem faceIntegral_zero (k p : ℕ) (x : ℝ) (β : Option (Fin n) → ℝ) (rate : Gap n → ℝ)
    {S : Finset (Gap n)} (hS : S.Nonempty) :
    faceIntegral k p x β rate S 0 = 0 :=
  activeIntegral_zero hS _ _

include hkp hpn hx in
theorem faceIntegral_order (β : Option (Fin n) → ℝ) (rate : Gap n → ℝ)
    {S : Finset (Gap n)} (hS : S.Nonempty) :
    (fun q : ℂ => q ^ S.card * faceIntegral k p x β rate S q)
      =O[𝓝 0] (fun q => q ^ (S.card + 1)) :=
  activeIntegral_order hS (analytic_faceIntegral hkp hpn hx β rate hS)

def correction (k p : ℕ) (x : ℝ) (β : Option (Fin n) → ℝ) (rate : Gap n → ℝ)
    (S : Finset (Gap n)) (q : ℂ) :=
  (∏ j ∈ S, (rate j : ℂ)) * (q ^ S.card * faceIntegral k p x β rate S q)

include hkp hpn hx in
theorem analytic_correction (β : Option (Fin n) → ℝ) (rate : Gap n → ℝ)
    {S : Finset (Gap n)} (hS : S.Nonempty) :
    AnalyticAt ℂ (correction k p x β rate S) 0 :=
  analyticAt_const.mul ((analyticAt_id.pow _).mul (analytic_faceIntegral hkp hpn hx β rate hS))

include hkp hpn hx in
theorem correction_order_four (β : Option (Fin n) → ℝ) (rate : Gap n → ℝ)
    {S : Finset (Gap n)} (hS : 3 ≤ S.card) :
    (correction k p x β rate S) =O[𝓝 0] (fun q => q ^ 4) :=
  have hS' : S.Nonempty := card_pos.mp (by omega)
  have h := (analytic_faceIntegral hkp hpn hx β rate hS').differentiableAt.isBigO_sub
  (face_order_four hS (F := faceIntegral k p x β rate S)
    (by simpa only [faceIntegral_zero k p x β rate hS', sub_zero] using h)).const_mul_left _


include hkp hpn hx in
theorem correction_order_two (β : Option (Fin n) → ℝ) (rate : Gap n → ℝ)
    {S : Finset (Gap n)} (hS : S.Nonempty) :
    (correction k p x β rate S) =O[𝓝 0] (fun q => q ^ 2) :=
  ((faceIntegral_order hkp hpn hx β rate hS).trans <| IsBigO.of_bound 1 <|
    (eventually_mem_set.mpr (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)).mono fun z hz => by
      simpa only [one_mul, norm_pow] using
        pow_le_pow_of_le_one (norm_nonneg z) (mem_ball_zero_iff.mp hz).le
          (Nat.succ_le_succ (card_pos.mpr hS))).const_mul_left _

include hkp hpn hx in
/-- The sum of all contributions with at least three active gaps,
including their rates, starts at relative order four. -/
theorem tail_order_four (β : Option (Fin n) → ℝ) (rate : Gap n → ℝ) :
    (fun q => ∑ S ∈ (univ : Finset (Gap n)).powerset with 3 ≤ S.card,
      correction k p x β rate S q) =O[𝓝 0] (fun q => q ^ 4) :=
  IsBigO.sum (fun _ h => correction_order_four hkp hpn hx β rate (mem_filter.mp h).2)

end OrderedGaps
end LadderBox
end
