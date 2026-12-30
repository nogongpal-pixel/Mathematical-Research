import K3.FacetAverage
import K3.ConeMeasure
import K3.Anchored

/-! A mean estimate for arbitrary symmetric comparison weights. The proof uses
the true equal cell masses, without any shape restriction on the comparison
cells or a BV assumption. -/
noncomputable section
open Posture MeasureTheory Filter Finset
namespace K3.Average
open Convergence
local instance meanCard : Fact (3 ≤ Fintype.card (Fin 4)) := ⟨by decide⟩
variable {k : ℕ} {v : Point k → ℝ}

def pairingLoss (v : Point k → ℝ) : ℝ := ∑ a, (weight a - v a)/2 * residual v a

def minCost (v : Point k → ℝ) : Boundary → ℝ :=
  Laguerre.envelope (fun a y => pairing (coord a) y) v

def delta (v : Point k → ℝ) := U k - minCost v

def slackAt (v : Point k → ℝ) (a : Point k) (y : Boundary) :=
  (pairing (coord a) y + weight a - U k y) +
  (pairing (coord a) y + v a - minCost v y)

def slack (v : Point k → ℝ) (y : Boundary) := ⨅ a, slackAt v a y

theorem min_le (v : Point k → ℝ) (a : Point k) (y : Boundary) :
    minCost v y ≤ pairing (coord a) y + v a :=
  Laguerre.envelope_le (c := fun a z => pairing (coord a) z) a y

theorem min_cell (v : Point k → ℝ) (a : Point k) (y : Boundary) (hy : y ∈ cell v a) :
    minCost v y = pairing (coord a) y + v a := by
  refine le_antisymm (min_le v a y) (le_ciInf fun b => ?_)
  simpa only [pairing_coord] using hy b

theorem min_cont (v : Point k → ℝ) : Continuous (minCost v) :=
  Laguerre.continuous_envelope fun a => continuous_pairing (coord a)

theorem min_perm (hv : Site.IsSymmetric v) (σ : Equiv.Perm (Fin 4)) (y : Boundary) :
    minCost v (σ • y) = minCost v y := by
  have h (τ : Equiv.Perm (Fin 4)) (z : Boundary) : minCost v (τ • z) ≤ minCost v z := by
    apply le_ciInf
    intro a
    exact (min_le v (τ • a) (τ • z)).trans_eq
      (by simp only [pairing_coord, cost_smul, hv τ a])
  exact le_antisymm (h σ y) (by simpa only [inv_smul_smul] using h σ⁻¹ (σ • y))

theorem slack_nonneg (v : Point k → ℝ) (y : Boundary) : 0 ≤ slack v y :=
  le_ciInf fun a => add_nonneg (sub_nonneg.mpr (U_le a y)) (sub_nonneg.mpr (min_le v a y))

variable [NeZero k]

theorem delta_cont (v : Point k → ℝ) : Continuous (delta v) :=
  (U_lipschitz k).continuous.sub (min_cont v)

omit [NeZero k] in
theorem delta_lo {b : Point k} {y : Boundary} (hy : y ∈ cell weight b) :
    weight b - v b ≤ delta v y := by
  simp only [delta, Pi.sub_apply]
  linarith only [U_cell b y hy, min_le v b y]

omit [NeZero k] in
theorem delta_hi {a : Point k} {y : Boundary} (hy : y ∈ cell v a) :
    delta v y ≤ weight a - v a := by
  simp only [delta, Pi.sub_apply]
  linarith only [min_cell v a y hy, U_le a y]

theorem slack_cont (v : Point k → ℝ) : Continuous (slack v) := by
  have hc : ∀ a, Continuous (slackAt v a) := fun a => ((continuous_pairing (coord a) |>.add continuous_const).sub
    (U_lipschitz k).continuous).add
    (((continuous_pairing (coord a)).add continuous_const).sub (min_cont v))
  rw [show slack v = Laguerre.envelope (slackAt v) (fun _ => 0) by
    funext y; simp [slack, Laguerre.envelope]]
  exact Laguerre.continuous_envelope hc

theorem slack_integral (ht : NoTies v) : (∫ x, slack v x ∂μ) ≤ pairingLoss v := by
  apply Cone.integral_le_pairing ht (ci (slack_cont v))
  intro a b x hx
  apply (ciInf_le (f := fun a => slackAt v a x) (Set.finite_range _).bddBelow a).trans
  have lo := delta_lo (v := v) hx.2
  simp only [delta, Pi.sub_apply] at lo
  unfold slackAt
  linarith only [lo, min_cell v a x hx.1]

theorem supports (v : Point k → ℝ) : Common (U k) (minCost v) (slack v) := by
  intro y
  obtain ⟨a, ha⟩ := Finite.ciInf_mem (fun a => slackAt v a y)
  change slackAt v a y = slack v y at ha
  unfold slackAt at ha
  exact ⟨coord a, fun z => by linarith only [ha, U_le a z, min_le v a y],
    fun z => by linarith only [ha, U_le a y, min_le v a z], pairing_bound a⟩

theorem delta_bound (hv : Site.IsSymmetric v) {N : ℕ} (hN : 0 < N) :
    (∫ x, |delta v x - avg (delta v)| ∂μ) ≤ 8/(N:ℝ) + 32*N*pairingLoss v :=
  (mean_bound hN (U_lipschitz k).continuous (min_cont v)
    (fun σ y => by simp only [Pi.sub_apply, U_smul, min_perm hv]) (slack_cont v)
    (slack_nonneg v) (supports v)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (slack_integral
        (noTies_of_symmetric hv)) (by positivity)))

theorem delta_integral (ht : NoTies v) :
    (∫ y, delta v y ∂μ) ≤ ∑ a, μ.real (cell v a) * (weight a - v a) := by
  rw [cell_integral ht (ci (delta_cont v))]
  refine sum_le_sum fun a _ => ?_
  have hm : MeasurableSet (cell v a) := by rw [cell_scale]; exact measurableSet_lagCell _ _
  refine (setIntegral_mono_on (ci (delta_cont v)).integrableOn
    (integrable_const (weight a - v a)) hm (fun _ h => delta_hi h)).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul]

theorem site_transfer (v : Point k → ℝ) (m : ℝ) :
    (∑ a, μ.real (cell weight a) * (|weight a - v a - m| + (weight a - v a))) ≤
      (∫ y, |delta v y - m| ∂μ) + ∫ y, delta v y ∂μ := by
  have hi : Integrable (fun y => |delta v y - m|) μ :=
    ci ((delta_cont v).sub continuous_const).abs
  have hj := ci (ρ := μ) (delta_cont v)
  rw [← integral_add hi hj, cell_integral (q := fun y => |delta v y - m| + delta v y) (weight_noTies k) (hi.add hj)]
  refine sum_le_sum fun a _ => ?_
  have hm : MeasurableSet (cell weight a) := by rw [cell_scale]; exact measurableSet_lagCell _ _
  rw [← smul_eq_mul, ← setIntegral_const]
  apply setIntegral_mono_on (integrable_const _) (hi.add hj).integrableOn hm
  intro y hy
  dsimp only [Pi.add_apply]
  have h := delta_lo (v := v) hy
  cases le_total (weight a - v a) m with
  | inl l =>
    rw [abs_of_nonpos (sub_nonpos.mpr l)]
    linarith only [neg_le_abs (delta v y - m)]
  | inr l =>
    rw [abs_of_nonneg (sub_nonneg.mpr l)]
    linarith only [h, le_abs_self (delta v y - m)]

theorem mean_transfer (ht : NoTies v) (m : ℝ) :
    (∑ a, μ.real (cell weight a) * |weight a - v a - m|) ≤
      (∫ y, |delta v y - m| ∂μ) + pairingLoss v := by
  have h := (site_transfer v m).trans (add_le_add le_rfl (delta_integral ht))
  have he : pairingLoss v =
      (∑ a, μ.real (cell v a) * (weight a - v a)) -
       ∑ a, μ.real (cell weight a) * (weight a - v a) := by
    rw [pairingLoss, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by unfold residual; ring
  simp only [mul_add, sum_add_distrib] at h
  rw [he]
  linarith only [h]

/-- Every finite comparison, including one with empty or very small cells.
The cardinal factor here is the true mass of each cell. -/
theorem mean_raw (hv : Site.IsSymmetric v) {N : ℕ} (hN : 0 < N) :
    (1 / (2 * (k:ℝ)^2 + 2)) * ∑ a, |weight a - v a - avg (delta v)| ≤
      8/(N:ℝ) + 32*N*pairingLoss v + pairingLoss v := by
  have h := mean_transfer (noTies_of_symmetric hv) (avg (delta v))
  simp only [weight_volume, ← Finset.mul_sum] at h
  exact h.trans (add_le_add (delta_bound hv hN) le_rfl)

theorem mean_opt (hv : Site.IsSymmetric v) {s : ℝ} (hs : 0 < s)
    (hb : pairingLoss v ≤ s^2) :
    (1 / (2 * (k:ℝ)^2 + 2)) * ∑ a, |weight a - v a - avg (delta v)| ≤
      40 * s + 33 * pairingLoss v := by
  let N := ⌈1/s⌉₊
  have hN : 1/s ≤ (N:ℝ) := Nat.le_ceil _
  have hNp : (0:ℝ) < N := lt_of_lt_of_le (by positivity : (0:ℝ) < 1/s) hN
  have hnu : (N:ℝ) < 1/s+1 := Nat.ceil_lt_add_one (by positivity)
  have hS : 0 ≤ pairingLoss v := K3.pairing_nonneg (noTies_of_symmetric hv)
  have low : 8/(N:ℝ) ≤ 8*s := (div_le_iff₀ hNp).mpr (by linarith [(div_le_iff₀ hs).mp hN])
  have hi : (N:ℝ)*pairingLoss v ≤ s + pairingLoss v := by
    refine (mul_le_mul_of_nonneg_right hnu.le hS).trans ?_
    rw [add_mul, one_mul]
    refine add_le_add ?_ le_rfl
    rw [one_div, inv_mul_le_iff₀ hs]
    simpa only [sq] using hb
  exact (mean_raw hv (Nat.cast_pos.mp hNp)).trans (by linarith only [low, hi])

theorem mean_root (hv : Site.IsSymmetric v) :
    (1 / (2 * (k:ℝ)^2 + 2)) * ∑ a, |weight a - v a - avg (delta v)| ≤
      40 * Real.sqrt (pairingLoss v) + 33 * pairingLoss v := by
  have hS : 0 ≤ pairingLoss v := K3.pairing_nonneg (noTies_of_symmetric hv)
  refine le_of_forall_pos_le_add fun ε he => ?_
  let s := Real.sqrt (pairingLoss v) + ε/40
  have hs : 0 < s := by unfold s; positivity
  have hb : pairingLoss v ≤ s^2 := by
    refine (Real.sq_sqrt hS).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ _)
    exact le_add_of_nonneg_right (by positivity)
  exact (mean_opt hv hs hb).trans_eq (by unfold s; ring)

/-- Discrete mean control in half-cost units, using only the pairing on the right.
There are no graph, regularity, lower volume or continuum hypotheses. -/
theorem mean_sites (hv : Site.IsSymmetric v) {t : ℕ} (label : Fin t ≃ Point k) :
    ((k:ℝ)⁻¹)^2 * ∑ i, |difference v label i - avg (delta v)/2| ≤
      80 * Real.sqrt (pairingLoss v) + 66 * pairingLoss v := by
  let f (a : Point k) := |weight a - v a - avg (delta v)|
  have hsum : (∑ i, |difference v label i - avg (delta v)/2|) = (∑ a, f a)/2 := by
    simp only [difference, ← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [← Finset.sum_div, Equiv.sum_comp label f]
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast NeZero.one_le
  have hk' : 0 < (k:ℝ) := zero_lt_one.trans_le hk
  have hm : (k:ℝ)⁻¹ ^ 2 / 2 ≤ 2 * (1 / (2 * (k:ℝ)^2 + 2)) := by
    field_simp
    nlinarith only [hk]
  rw [hsum, ← mul_div_assoc, mul_div_right_comm]
  refine (mul_le_mul_of_nonneg_right hm (show 0 ≤ ∑ a, f a from
    Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (mean_root hv) zero_le_two).trans_eq (by ring)

end K3.Average
