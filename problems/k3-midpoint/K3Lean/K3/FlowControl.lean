import K3.MeanControl

/-! Local error and transport cost tests, with no assumed Poincaré inequality.
A single point-pair flow replaces the two flows with distributed sinks. -/
open Posture Filter Finset
noncomputable section
namespace K3
open Energy Average

/-- Pointwise defect of a proposed flow, in area units. -/
structure ApproxFlow (g : Graph) (h : ℝ) (F : Fin g.n → ℝ) (A : ℝ) where
  q : Fin g.m → ℝ
  defect : ∀ i, |F i - g.div q i| ≤ A * h^2
  cost : g.cost q ≤ A^2

def dipole {t : ℕ} (x z i : Fin t) : ℝ :=
  (if i = x then 1 else 0) - (if i = z then 1 else 0)

theorem dipole_mass {t : ℕ} (x z : Fin t) : ∑ i, dipole x z i = 0 := by
  simp [dipole, sum_sub_distrib]

theorem dipole_val {t : ℕ} (x z : Fin t) (d : Fin t → ℝ) :
    ∑ i, d i * dipole x z i = d x - d z := by
  simp [dipole, mul_sub, sum_sub_distrib, mul_ite]

namespace Flow
variable {k : ℕ} {g : Graph} {label : Fin g.n ≃ Point k}
  {v : Point k → ℝ} {F : Fin g.n → ℝ} {A : ℝ}

/-- The sum on the right uses the actual cells, regardless of the graph indexing. -/
theorem pairing_eq (v : Point k → ℝ) {t : ℕ} (p : Fin t ≃ Point k) :
    (∑ i, difference v p i * residual v (p i)) = pairingLoss v :=
  Equiv.sum_comp p (fun a => (weight a - v a)/2 * residual v a)

variable [NeZero k]

theorem test (hv : Site.IsSymmetric v)
    (hs : g.energy (difference v label) ≤ 2 * pairingLoss v)
    (hF : ∑ i, F i = 0) (hA : 0 ≤ A) (f : ApproxFlow g (k:ℝ)⁻¹ F A) :
    |∑ i, difference v label i * F i| ≤
      A * (82 * Real.sqrt (pairingLoss v) + 66 * pairingLoss v) := by
  let d := difference v label
  let m := avg (delta v)/2
  let R (i : Fin g.n) := F i - g.div f.q i
  have split : (∑ i, d i * F i) =
      (∑ i, d i * g.div f.q i) + ∑ i, (d i - m) * R i := by
    have h1 : (∑ i, d i * F i) = ∑ i, (d i - m) * F i := by
      simp [sub_mul, sum_sub_distrib, ← mul_sum, hF]
    rw [h1, ← g.centered d f.q m, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by dsimp [R]; ring
  have hS : 0 ≤ pairingLoss v := K3.pairing_nonneg (noTies_of_symmetric hv)
  have root : Real.sqrt (g.energy d) ≤ 2 * Real.sqrt (pairingLoss v) := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, by rw [mul_pow, Real.sq_sqrt hS]; linarith only [hs,hS]⟩
  have rem := weighted_remainder (fun i => d i - m) R _ f.defect
  have hM := mul_le_mul_of_nonneg_left (mean_sites hv label) hA
  have hq := (g.cs d f.q A hA f.cost).trans (mul_le_mul_of_nonneg_right root hA)
  change |∑ i, d i * F i| ≤ _
  rw [split]
  refine (abs_add_le _ _).trans ?_
  unfold d m at *
  linarith only [hq,rem,hM]

theorem absorb {S q : ℝ} (hp : 0 ≤ S) (hq : 0 ≤ q) (hsmall : 164*q ≤ 1)
    (h : |S| ≤ q * (82 * Real.sqrt S + 66 * S)) :
    82 * Real.sqrt S + 66 * S ≤ 24272*q := by
  have sq : Real.sqrt S ≤ 164*q := by
    rcases eq_or_lt_of_le hp with he|he
    · rw [← he, Real.sqrt_zero]
      positivity
    have hq' : 66*q ≤ 1/2 := by linarith only [hsmall,hq]
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.2 he)
    rw [Real.mul_self_sqrt hp]
    linarith only [mul_le_mul_of_nonneg_right hq' hp, h, le_abs_self S]
  have hS : S ≤ Real.sqrt S := by
    exact (Real.mul_self_sqrt hp).symm.le.trans
      (mul_le_of_le_one_right (Real.sqrt_nonneg _) (sq.trans hsmall))
  linarith only [sq, hS]

theorem estimate (hv : Site.IsSymmetric v)
    (hs : g.energy (difference v label) ≤ 2 * pairingLoss v)
    {B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hsmall : 164*A ≤ 1)
    (f : ApproxFlow g (k:ℝ)⁻¹ (fun i => residual v (label i)) A)
    {x z : Fin g.n} (p : ApproxFlow g (k:ℝ)⁻¹ (dipole x z) B) :
    |difference v label x - difference v label z| ≤ B * (24272*A) := by
  have R := test hv hs (total_residual (noTies_of_symmetric hv) label) hA f
  rw [pairing_eq] at R
  have h := test hv hs (dipole_mass x z) hB p
  rw [dipole_val] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (absorb (K3.pairing_nonneg (noTies_of_symmetric hv)) hA hsmall R) hB)

end Flow

namespace Flow

open Anchored

/-- One finite problem using a comparison profile on the actual K3 sites.
The only requested flows correct the measured area imbalance and transfer
one unit from the midpoint to the face center, up to diffuse error. -/
structure Tests (r : ℕ) (C : ℝ) where
  p : Profile r
  g : Graph
  label : Fin g.n ≃ SiteR r
  correct : ApproxFlow g (mesh (sample r)) (fun i => residual p.v (label i))
    (C * mesh (sample r)^2)
  source : ApproxFlow g (mesh (sample r))
    (dipole (label.symm (mid (sample r))) (label.symm (center r))) (C * rootLog (sample r))

variable {r : ℕ} {C : ℝ}

theorem Tests.error (T : Tests r C) (hc : 0 ≤ C)
    (hsmall : 164*(C * mesh (sample r)^2) ≤ 1)
    (hs : T.g.energy (difference T.p.v T.label) ≤ 2 * pairingLoss T.p.v) :
    |(atMid (sample r) - limitWeight) / 2 - closedKernel (mesh (sample r))| ≤
      (24272*C^2) * mesh (sample r)^2 * rootLog (sample r) := by
  have ht := estimate T.p.symmetric hs (mul_nonneg hc (sq_nonneg _))
    (mul_nonneg hc (Real.sqrt_nonneg _)) hsmall T.correct T.source
  simp only [difference, Equiv.apply_symm_apply, Profile.anchor, center_zero, Profile.value,
    sub_zero, zero_div] at ht
  have hg := Green.value_eq (show 0 < mesh (sample r) from inv_pos.mpr (scale_pos _))
  rw [show Green.value (mesh (sample r)) = closedKernel (mesh (sample r)) from hg] at ht
  refine le_trans (le_of_eq ?_) (ht.trans_eq (by unfold rootLog; ring))
  exact congrArg abs (by unfold atMid; ring)

theorem eventually_small (C : ℝ) : ∀ᶠ r in atTop, 164*(C * mesh (sample r)^2) ≤ 1 := by
  have ht : Tendsto (fun r => mesh (sample r)) atTop (nhds 0) :=
    (scale_tendsto.comp sample_tendsto).inv_tendsto_atTop
  have h := (tendsto_const_nhds (x := (164:ℝ))).mul
    ((tendsto_const_nhds (x := C)).mul (ht.pow 2))
  rw [show 164 * (C * (0:ℝ)^2) = 0 by ring] at h
  exact h.eventually (ge_mem_nhds zero_lt_one)

/-- A graph condition will be derived from the interfaces of the comparison
cells. This lemma is independent of how that derivation is performed. -/
theorem via_tests (hc : 0 ≤ C)
    (h : ∀ᶠ r in atTop, ∃ T : Tests r C,
      T.g.energy (difference T.p.v T.label) ≤ 2 * pairingLoss T.p.v) : ProblemOne := by
  refine ⟨midpoint_convergence, ?_, lead_neg⟩
  change Tendsto (sampledRate limitWeight) atTop (nhds lead)
  apply transfer (f := fun r => atMid (sample r) - limitWeight)
    (C := 24272*C^2) sampleScale_tendsto
  filter_upwards [h, eventually_small C] with r hr hsmall
  obtain ⟨T,hT⟩ := hr
  rw [sampleScale_eq]
  exact T.error hc hsmall hT

end Flow
end K3
