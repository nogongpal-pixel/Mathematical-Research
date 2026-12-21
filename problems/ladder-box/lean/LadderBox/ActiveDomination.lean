import LadderBox.GammaBounds

/-!
# Domination on the active-gap product

The Gamma shifts and all active spacings are bounded at the same time.
The densities' prefactors are left outside the active integral.
-/

noncomputable section
namespace LadderBox
open MeasureTheory Real Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
abbrev unitCube (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => volume.restrict (Set.Ioo (0 : ℝ) 1))
abbrev ladderMeasure (κ ι : Type*) [Fintype κ] [Fintype ι] :=
  (positiveOrthant κ).prod (unitCube ι)
def activeWeight (S : Finset ι) (β : κ → ℝ) (rate : ι → ℝ) (q : ℂ)
    (w : (κ → ℝ) × (ι → ℝ)) : ℂ :=
  shiftedGamma β q w.1 * ∏ j ∈ S,
    Complex.exp (((rate j : ℂ) * q - 1) * (Real.log (w.2 j) : ℂ))

theorem ae_unitCube (ι : Type*) [Fintype ι] :
    ∀ᵐ y ∂unitCube ι, ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [unitCube, ← Measure.restrict_pi_pi]
  exact (ae_restrict_mem (MeasurableSet.univ_pi fun i => measurableSet_Ioo)).mono
    (fun _ h => Set.mem_univ_pi.mp h)

theorem ae_ladderMeasure (κ ι : Type*) [Fintype κ] [Fintype ι] :
    ∀ᵐ w ∂ladderMeasure κ ι, (∀ i, 0 < w.1 i) ∧ (∀ j, w.2 j ∈ Set.Ioo (0 : ℝ) 1) :=
  (Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (ae_positiveOrthant κ)).and
    (Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually (ae_unitCube ι))

open Classical in
/-- Coordinates outside the finite active set have exponent zero. -/
def gapGuard (S : Finset ι) (v : ℝ) (y : ι → ℝ) :=
  ∏ j, y j ^ (if j ∈ S then v else (0 : ℝ))

open Classical in
theorem gapGuard_integrable (S : Finset ι) {v : ℝ} (hv : -1 < v) :
    Integrable (gapGuard S v) (unitCube ι) :=
  Integrable.fintype_prod (f := fun j (x : ℝ) => x ^ (if j ∈ S then v else (0 : ℝ)))
    (μ := fun _ : ι => volume.restrict (Set.Ioo (0 : ℝ) 1))
    (fun _ => (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
      (iteInduction (fun _ => hv) (fun _ => neg_one_lt_zero)))

open Classical in
theorem gapGuard_eq (S : Finset ι) (v : ℝ) (y : ι → ℝ) :
    gapGuard S v y = ∏ j ∈ S, y j ^ v :=
  calc
    _ = ∏ j, if j ∈ S then y j ^ v else 1 := prod_congr rfl
      (fun j _ => by simp only [apply_ite (fun u : ℝ => y j ^ u), rpow_zero])
    _ = _ := by rw [prod_ite_mem, univ_inter]


/-- Pointwise absolute value of a continued active density, including the
fractional power supplied by the finite difference estimate. -/
theorem norm_gap_shift_le {y a L R : ℝ} {q : ℂ} (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (ha : |a| ≤ L) (hq : ‖q‖ ≤ R) (v : ℝ) :
    ‖Complex.exp (((a : ℂ) * q - 1) * (Real.log y : ℂ))‖ * y ^ v ≤
      y ^ (v - L * R - 1) :=
  calc
    _ = y ^ (a * q.re - 1) * y ^ v := by
      simp only [Complex.norm_exp, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, mul_zero, zero_mul, sub_zero,
        rpow_def_of_pos hy.1, mul_comm (log y)]
    _ = y ^ (a * q.re - 1 + v) := (rpow_add hy.1 _ _).symm
    _ ≤ _ := rpow_le_rpow_of_exponent_ge hy.1 hy.2.le (by
      linarith [(abs_le.mp (gammaShift_le ha hq)).1])

theorem activeGap_dominated {y : ι → ℝ} (hy : ∀ j, y j ∈ Set.Ioo (0 : ℝ) 1)
    {S : Finset ι} {rate : ι → ℝ} {q : ℂ} {L R : ℝ}
    (hrate : ∀ j ∈ S, |rate j| ≤ L) (hq : ‖q‖ ≤ R) (v : ℝ) :
    ‖∏ j ∈ S, Complex.exp (((rate j : ℂ) * q - 1) * (Real.log (y j) : ℂ))‖ *
      (∏ j ∈ S, y j ^ v) ≤ gapGuard S (v - L * R - 1) y :=
  calc
    _ = ∏ j ∈ S, ‖Complex.exp (((rate j : ℂ) * q - 1) * (Real.log (y j) : ℂ))‖ *
        y j ^ v := by rw [norm_prod, prod_mul_distrib]
    _ ≤ ∏ j ∈ S, y j ^ (v - L * R - 1) :=
      prod_le_prod (fun j _ => mul_nonneg (norm_nonneg _) (rpow_nonneg (hy j).1.le _))
        (fun j hj => norm_gap_shift_le (hy j) (hrate j hj) hq v)
    _ = _ := (gapGuard_eq _ _ _).symm

/-- Fix all exponents of the majorant before varying the parameter. -/
theorem activeWeight_le {w : (κ → ℝ) × (ι → ℝ)}
    (ht : ∀ i, 0 < w.1 i) (hy : ∀ j, w.2 j ∈ Set.Ioo (0 : ℝ) 1)
    {S : Finset ι} {β : κ → ℝ} {rate : ι → ℝ} {q : ℂ}
    {R b L C K r H d δ : ℝ} (v : ℝ)
    (hβ : ∀ i, |β i| ≤ b) (hrate : ∀ j ∈ S, |rate j| ≤ L) (hq : ‖q‖ ≤ R)
    (hK : 0 ≤ K) (hC : 1 + K ≤ C * exp (2 * gammaLogSize w.1))
    (hr : 0 ≤ r) (hH : r ≤ H) (hδ : 0 < δ) (hd : b * R + 2 * H + δ ≤ d) :
    ‖activeWeight S β rate q w‖ * (1 + K) ^ r * (∏ j ∈ S, w.2 j ^ v) ≤
      gammaEnvelope C H d δ (fun _ => 0) w.1 * gapGuard S (v - L * R - 1) w.2 :=
  have h₁ := shiftedGamma_dominated ht hβ hq hK hC hr hH hδ hd
  have h₂ := activeGap_dominated hy hrate hq v
  have hn : 0 ≤ ‖shiftedGamma β q w.1‖ * (1 + K) ^ r :=
    mul_nonneg (norm_nonneg _) (rpow_nonneg (add_nonneg zero_le_one hK) _)
  calc
    _ = (‖shiftedGamma β q w.1‖ * (1 + K) ^ r) *
        (‖∏ j ∈ S, Complex.exp (((rate j : ℂ) * q - 1) * (Real.log (w.2 j) : ℂ))‖ *
          (∏ j ∈ S, w.2 j ^ v)) := by
      rw [activeWeight, norm_mul, mul_right_comm _ _ ((1 + K) ^ r), mul_assoc]
    _ ≤ _ := mul_le_mul h₁ h₂ (mul_nonneg (norm_nonneg _)
      (prod_nonneg fun j _ => rpow_nonneg (hy j).1.le _)) (hn.trans h₁)


/-- Joint integrability for section 3. The gamma-coefficient budget can be
chosen after the sample point is known. The selected envelope is independent
of that choice and of every complex parameter in the prescribed disk. -/
theorem activeWeight_dominated {S : Finset ι} {β : κ → ℝ} {rate : ι → ℝ}
    {n : ℕ} {R η b L : ℝ} (C : ℝ) (hR : 0 < R) (hη : 0 < η)
    (hb : 0 ≤ b) (hβ : ∀ i, |β i| ≤ b)
    (hrate : ∀ j ∈ S, |rate j| ≤ L)
    (hgap : L * R < η / S.card)
    (hshape : b * R + 2 * (2 * n * R + η) < 1) :
    ∃ B : ((κ → ℝ) × (ι → ℝ)) → ℝ, Integrable B (ladderMeasure κ ι) ∧
      ∀ᵐ w ∂ladderMeasure κ ι, (∀ i, 0 < w.1 i) ∧ (∀ j, w.2 j ∈ Set.Ioo (0 : ℝ) 1) ∧
        ∀ K : ℝ, 0 ≤ K → 1 + K ≤ C * exp (2 * gammaLogSize w.1) →
        ∀ q : ℂ, ‖q‖ < R → ‖activeWeight S β rate q w‖ *
          (1 + K) ^ (2 * n * ‖q‖ + η) * (∏ j ∈ S, w.2 j ^ (η / S.card)) ≤ B w :=
  let H := 2 * (n : ℝ) * R + η
  let A := b * R + 2 * H
  let δ := (1 - A) / 2
  have hA : A < 1 := hshape
  have hA₀ : 0 ≤ A := add_nonneg (mul_nonneg hb hR.le)
    (mul_nonneg zero_le_two (add_nonneg (mul_nonneg (mul_nonneg zero_le_two
      (Nat.cast_nonneg _)) hR.le) hη.le))
  have hδ : 0 < δ := half_pos (sub_pos.mpr hA)
  have hd : A + δ < 1 := by linarith [show δ = (1 - A) / 2 from rfl]
  have hgap' : -1 < η / S.card - L * R - 1 := by linarith
  have hg := gammaEnvelope_integrable (add_nonneg hA₀ hδ.le) hd C H δ (fun _ : κ => 0)
  have hy := gapGuard_integrable S hgap'
  ⟨_, hg.mul_prod hy, (ae_ladderMeasure κ ι).mono fun w hw =>
    ⟨hw.1, hw.2, fun K hK hC q hq =>
      activeWeight_le hw.1 hw.2 _ hβ hrate hq.le hK hC
        (add_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _))
          (norm_nonneg _)) hη.le)
        (add_le_add_right (mul_le_mul_of_nonneg_left hq.le
          (mul_nonneg zero_le_two (Nat.cast_nonneg n))) η)
        hδ le_rfl⟩⟩

end LadderBox
end
