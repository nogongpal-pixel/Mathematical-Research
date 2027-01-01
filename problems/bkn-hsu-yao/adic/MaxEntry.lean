/- Model ID: GPT-6 (exact ID unavailable) -/
import Characters

namespace BKN.Five

/-- The maximum entry norm is attained and equals a nonnegative integral power of five. -/
theorem maxEntry (A : SL) :
    ∃ i : ℕ, (∀ r s : Fin 2, ‖A r s‖ ≤ (5:ℝ)^i) ∧ ∃ r s : Fin 2, ‖A r s‖ = (5:ℝ)^i :=
  let ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ
    (fun y : Fin 2 × Fin 2 => ‖A y.1 y.2‖) Finset.univ_nonempty
  let a := A x.1 x.2
  have hA : ∀ r s : Fin 2, ‖A r s‖ ≤ ‖a‖ := fun r s => hx (r,s) (Finset.mem_univ _)
  have hdet : A 0 0 * A 1 1 + -(A 0 1 * A 1 0) = 1 :=
    (sub_eq_add_neg _ _).symm.trans ((Matrix.det_fin_two _).symm.trans A.det_coe)
  have hsq : (1:ℝ)^2 ≤ ‖a‖^2 := calc
    _ = ‖A 0 0 * A 1 1 + -(A 0 1 * A 1 0)‖ := by rw [hdet, norm_one, one_pow]
    _ ≤ _ := (Padic.nonarchimedean _ _).trans (by
      rw [norm_neg, norm_mul, norm_mul, sq]
      exact max_le
        (mul_le_mul (hA 0 0) (hA 1 1) (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul (hA 0 1) (hA 1 0) (norm_nonneg _) (norm_nonneg _)))
  have h1 := le_of_sq_le_sq hsq (norm_nonneg a)
  have ha := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one h1)
  have he : ‖a‖ = (5:ℝ)^(-a.valuation) := by
    simpa only [Nat.cast_ofNat] using Padic.norm_eq_zpow_neg_valuation ha
  have hn : 0 ≤ -a.valuation :=
    le_of_not_gt fun h => not_lt.mpr (h1.trans he.le)
      (zpow_lt_one_of_neg₀ (show (1:ℝ) < 5 by norm_num) h)
  have hpow : ‖a‖ = (5:ℝ)^(-a.valuation).toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg hn, he]
  ⟨_, fun r s => (hA r s).trans hpow.le, x.1, x.2, hpow⟩

end BKN.Five
