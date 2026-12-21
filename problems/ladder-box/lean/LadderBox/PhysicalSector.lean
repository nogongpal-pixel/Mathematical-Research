import LadderBox.SectorTransfer
import LadderBox.Expansion

/-!
# Full normalized integral in the gamma and gap coordinates

The positive-real integral here has one integrand per sector, with all
gaps present. Its equality to the finite sum used to define the analytic
continuation follows from Fubini and normalized inactive densities.
The initial Schwinger coordinate transformations are a separate issue.
-/

noncomputable section
namespace LadderBox.OrderedGaps
open MeasureTheory Filter Asymptotics Finset
open scoped Topology

variable {n k p : ℕ} {x q : ℝ}

/-- At empty support the Laplace factor is one. Every gap coordinate is
inactive and has unit Lebesgue mass. -/
theorem correction_empty (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x)
    (β : Option (Fin n) → ℝ) (rate : Gap n → ℝ) (z : ℂ) :
    correction k p x β rate ∅ z =
      ∫ t, shiftedGamma β z t ∂positiveOrthant (Option (Fin n)) :=
  have he : ∀ᵐ w ∂sectorMeasure n, gapDelta (laplaceCorner k p x z w) ∅ = 1 :=
    (ae_ladderMeasure (Option (Fin n)) (Gap n)).mono fun w hw =>
      calc
        _ = gapDelta ((Sector.ofGamma hkp hpn hx hw.1).face w.2 z) ∅ :=
          congrArg (fun f => gapDelta f ∅) (laplaceCorner_eq hkp hpn hx hw.1 w.2 z)
        _ = 1 := (Sector.ofGamma hkp hpn hx hw.1).empty_face w.2 z
  calc
    _ = ∫ w, activeWeight ∅ β rate z w * gapDelta (laplaceCorner k p x z w) ∅
        ∂sectorMeasure n := by
      rw [correction, prod_empty, card_empty, pow_zero, one_mul, one_mul]
      rfl
    _ = ∫ w, activeWeight ∅ β rate z w ∂sectorMeasure n :=
      integral_congr_ae (he.mono fun w hw => (congrArg (activeWeight ∅ β rate z w * ·)
        hw).trans (mul_one _))
    _ = _ := activeWeight_empty_integral (Gap n) β rate z

/-- The unsplit positive-real sector, including its overall tilt. -/
def fullSector (n k p : ℕ) (x q : ℝ) : ℂ :=
  tilt n k x q * sectorIntegral k p x (sectorShift n k) (gapRate n k p) q

/-- Explicit shape and density checks give absolute convergence of every
sector integrand. -/
theorem fullSector_integrable (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x)
    (hq : 0 < q) (hs : 2 * (n : ℝ) * q < 1) :
    Integrable (fun w => activeWeight univ (sectorShift n k) (gapRate n k p) q w *
      laplaceCorner k p x q w univ) (sectorMeasure n) :=
  sector_integrable hkp hpn hx hq (sectorShift_shapes (hkp.trans hpn) hq.le hs)
    (gapRate_pos n k p)

theorem fullSector_eq (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x)
    (hq : 0 < q) (hs : 2 * (n : ℝ) * q < 1) :
    fullSector n k p x q = sectorValue n k p x q :=
  have hem : (∅ : Finset (Gap n)) ∈ (univ : Finset (Gap n)).powerset :=
    mem_powerset.mpr (empty_subset _)
  by
    rw [fullSector, sectorIntegral_eq_sum hkp hpn hx hq
      (sectorShift_shapes (hkp.trans hpn) hq.le hs) (gapRate_pos n k p),
      ← add_sum_erase _ _ hem, mul_add, correction_empty hkp hpn hx]
    rfl

/-- The independent binomial count average of the full product integrals. -/
def fullNormalized (n : ℕ) (x q : ℝ) : ℂ :=
  ∑ k ∈ range (n + 1), ∑ p ∈ range (n + 1),
    (((n.choose k : ℝ) * n.choose p / 4^n : ℝ) : ℂ) *
      fullSector n (min k p) (max k p) x q

theorem fullNormalized_eq (hx : 0 < x) (hq : 0 < q) (hs : 2 * (n : ℝ) * q < 1) :
    fullNormalized n x q = normalized n x q :=
  sum_congr rfl fun _ hk => sum_congr rfl fun _ hp =>
    congrArg (_ * ·) (fullSector_eq min_le_max
      (max_le (Nat.le_of_lt_succ (mem_range.mp hk))
        (Nat.le_of_lt_succ (mem_range.mp hp))) hx hq hs)

theorem fullNormalized_eq_strip (hn : 0 < n) (hx : 0 < x)
    (hq : 0 < q) (hs : q < 1 / (2 * (n : ℝ))) :
    fullNormalized n x q = normalized n x q :=
  fullNormalized_eq hx hq
    ((mul_comm _ q).trans_lt ((lt_div_iff₀ (mul_pos zero_lt_two (Nat.cast_pos.mpr hn))).mp hs))

theorem fullNormalized_eq_near (n : ℕ) (hx : 0 < x) :
    fullNormalized n x =ᶠ[𝓝[>] 0] fun q => normalized n x q :=
  have hq : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  have hs : ∀ᶠ u : ℝ in 𝓝[>] 0, 2 * (n : ℝ) * u < 1 :=
    ((show ContinuousAt (fun u => 2 * (n : ℝ) * u) (0 : ℝ) from
      continuousAt_const.mul continuousAt_id).tendsto.eventually_lt_const
      (show 2 * (n : ℝ) * 0 < 1 by simp)).filter_mono nhdsWithin_le_nhds
  (hq.and hs).mono fun _ h => fullNormalized_eq hx h.1 h.2

/-- The unsplit full product integral has a holomorphic extension at zero. -/
theorem fullNormalized_continuation (n : ℕ) (hx : 0 < x) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧
      fullNormalized n x =ᶠ[𝓝[>] 0] fun q => F q :=
  ⟨normalized n x, analytic_normalized n hx, fullNormalized_eq_near n hx⟩

/-- The constant and linear terms hold directly for the positive-real integral. -/
theorem fullNormalized_linear (n : ℕ) (hx : 0 < x) :
    (fun q : ℝ => fullNormalized n x q - ((1 - q*n*tieMass n*Real.log x : ℝ) : ℂ))
      =O[𝓝[>] 0] fun q => q^2 :=
  ((normalized_linear n hx).mono nhdsWithin_le_nhds).congr'
    ((fullNormalized_eq_near n hx).symm.mono fun _ h => congrArg (· - _) h) EventuallyEq.rfl

end LadderBox.OrderedGaps
end
