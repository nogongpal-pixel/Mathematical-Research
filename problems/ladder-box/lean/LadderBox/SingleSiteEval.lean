import LadderBox.RowHypotheses
import LadderBox.Observables

/-! # The shape shifts at the four possible singleton ratios -/
noncomputable section
namespace LadderBox.OrderedGaps
open Rates Real
open LadderBox.Sector (zetaNat)
variable {n k p : ℕ} {x : ℝ} {v : Values}

private theorem x_site {a : Gap n} (h : singletonKind k p a = .X) :
    a.2.val < k := by
  simp only [singletonKind] at h
  split_ifs at h
  all_goals first | contradiction | omega

private theorem y_site {a : Gap n} (h : singletonKind k p a = .Y) :
    k ≤ a.2.val := by
  simp only [singletonKind] at h
  split_ifs at h
  all_goals first | contradiction | omega

private theorem w_site {a : Gap n} (h : singletonKind k p a = .W) :
    k ≤ (previousSite a.2).val ∧ k ≤ a.2.val := by
  simp only [singletonKind] at h
  split_ifs at h
  all_goals first | contradiction | (simp only [previousSite]; omega)

theorem single_eq_of_reductions (hx : 0 < x)
    (hA : v.A = Obs.A x) (hA' : v.A' = Obs.A x⁻¹)
    (hB : v.B = Obs.B x) (hB' : v.B' = Obs.B x⁻¹)
    (hK : v.K = Obs.K x) (hK' : v.K' = Obs.K x⁻¹)
    (hW : Obs.A 1 + Obs.B 1 + Obs.K 1 = zetaNat 3)
    (a : Gap n)
    (hr : ∀ {i j : Option (Fin n)}, i ≠ j → ∀ {z : ℝ}, 0 < z →
      (∀ t : Option (Fin n) → ℝ, (∀ m, 0 < t m) → singletonCoeff k p x t a = z*t i/t j) →
      singleContribution n k p x a = gapRate n k p a *
        ((2*(k:ℝ)-n)*log x*Scalar.I z + sectorShift n k i * Obs.A z +
          sectorShift n k j * Obs.B z - Obs.K z - gapRate n k p a * Scalar.T z))
    (hu : (∀ t : Option (Fin n) → ℝ, (∀ m, 0 < t m) → singletonCoeff k p x t a = 1) →
      singleContribution n k p x a = gapRate n k p a *
        ((2*(k:ℝ)-n)*log x*zetaNat 2/2 - zetaNat 3/4 - gapRate n k p a * (3*zetaNat 3/4)))
    (ho : (∀ t : Option (Fin n) → ℝ, (∀ m, 0 < t m) → singletonCoeff k p x t a = 0) →
      singleContribution n k p x a = 0) :
    singleContribution n k p x a = singleEntry n k p x v a := by
  cases h : singletonKind k p a with
  | X =>
    rw [hr (Option.some_ne_none a.2) hx (by intro t _; simp only [singletonCoeff, h])]
    simp only [singleEntry, h, kindValue, sectorShift, if_pos (x_site h), hA, hB, hK]
    ring
  | Y =>
    rw [hr (Ne.symm (Option.some_ne_none a.2)) (inv_pos.mpr hx) (by
      intro t _
      simp only [singletonCoeff, h, div_mul_eq_div_div, inv_mul_eq_div])]
    simp only [singleEntry, h, kindValue, sectorShift, if_neg (y_site h).not_gt, hA', hB', hK']
    ring
  | Z =>
    rw [hu (by intro t _; simp only [singletonCoeff, h])]
    simp only [singleEntry, h, kindValue]
  | W =>
    have hne : some (previousSite a.2) ≠ some a.2 :=
      fun e => previousSite_ne_of_W h (Option.some.inj e)
    rw [hr hne zero_lt_one (by intro t _; simp only [singletonCoeff, h, one_mul])]
    simp only [singleEntry, h, kindValue, sectorShift, if_neg (w_site h).1.not_gt,
      if_neg (w_site h).2.not_gt, Scalar.I_one_zeta, Scalar.T_one_zeta]
    rw [← hW]
    ring
  | off =>
    rw [ho (by intro t _; simp only [singletonCoeff, h])]
    simp [singleEntry, h, kindValue]

end LadderBox.OrderedGaps
end
