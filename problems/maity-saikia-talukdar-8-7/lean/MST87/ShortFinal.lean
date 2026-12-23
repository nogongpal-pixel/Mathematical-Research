import MST87.Pass2
import MST87.LastBisect

/-!
The modulo 512 dissection is unconditional. In particular, no Radu/Sturm
principle and no external coefficient computation is used in this file.
The last implication, separately, takes an analytic criterion.
-/
namespace MST87
open PowerSeries Cubic
noncomputable section

theorem pick_eighteen :
    (512:PS) ∣ pick 2 1 (get2 (get2 JJ)) - 128 * smallForm := by
  have h := get_dvd (m:=2) (i:=1) two_picks
  exact (sub_add_sub_cancel _ _ _ : pick 2 1 (get2 (get2 JJ)) - pick 2 1 ((E:PS) * G z) +
    (pick 2 1 ((E:PS) * G z) - 128 * smallForm) =
    pick 2 1 (get2 (get2 JJ)) - 128 * smallForm) ▸ dvd_add h last_bisect

theorem short_reduction : ShortReduction := by
  intro n
  have e : coeff n (pick 2 1 (get2 (get2 JJ))) = coeff (18*n+17) JJ := by
    unfold get2
    rw [coeff_pick,coeff_pick,coeff_pick]
    rw [show 3*(3*(2*n+1)+2)+2 = 18*n+17 by omega]
  obtain ⟨x,hx⟩ := pick_eighteen
  rw [← e, ← coeff_C_mul, map_ofNat, Int.modEq_iff_dvd,← map_sub,← neg_sub,hx,map_neg,
    ← map_ofNat (PowerSeries.C (R := ℤ)) 512,coeff_C_mul]
  exact dvd_neg.mpr (dvd_mul_right _ _)

/-- A congruence for every 72n+69, relating the original product to F₁¹⁴ F₃³. -/
theorem seventy_two (n : ℕ) :
    t (72*n+69) ≡ 128 * coeff n smallForm [ZMOD 512] :=
  small_congruence short_reduction n

/-- Exact equivalence of the original conjecture with the 7-section congruence. -/
theorem equiv_seven : AllIndices t ↔ ShortAll := small_equivalence short_reduction

/-- An unconditional finite check for the original three progressions. -/
theorem first_23 (B n : ℕ) (hB : B=1365 ∨ B=2373 ∨ B=2877) (hn : n ≤ 22) :
    t (3528*n+B) ≡ 0 [ZMOD 512] := by
  obtain ⟨i,hi,rfl⟩ := (short_offsets _).mp hB
  have h := seventy_two (49*n+i)
  have hc := small_initial i hi n hn
  rw [show 3528*n+(72*i+69) = 72*(49*n+i)+69 by omega]
  rw [Int.ModEq] at h hc ⊢
  omega

/-- The only input is the specialization of the analytic theorem. -/
theorem conjecture_8_7_of_short_criterion (radu : ShortCriterion)
    (B n : ℕ) (hB : B=1365 ∨ B=2373 ∨ B=2877) :
    t (3528*n+B) ≡ 0 [ZMOD 512] :=
  equiv_seven.mpr (short_extend radu small_initial) B hB n

end
end MST87
