import LadderBox.GapRatio

/-!
# Coefficient budget and pointwise domination for actual ladder ratios
-/

namespace LadderBox.OrderedGaps

open Finset

variable {n : ℕ} (r : Sector n) (i : Fin n)

/-- Sum of all normalized coefficients in one row, including the constant. -/
noncomputable def Sector.rowMass (r : Sector n) (i : Fin n) : ℝ :=
  (r.τ + 3 * ∑ j ∈ Iic i, r.t j) / (if i.val < r.k then r.τ else r.t i)

noncomputable def Sector.budget (r : Sector n) : ℝ := 1 + ∑ i, r.rowMass i

theorem Sector.rowMass_eq :
    r.rowMass i = ∑ s ∈ sources i, r.normalized i s :=
  have hw : r.weight (mainTerm r.k r.p i) = if i.val < r.k then r.τ else r.t i := by
    simp only [mainTerm]
    split_ifs <;> rfl
  have hsum : ∑ s ∈ sources i, r.weight s = r.τ + 3 * ∑ j ∈ Iic i, r.t j := by
    simp only [sources_sum, weight, sum_add_distrib]
    ring
  by simp only [rowMass, normalized, div_eq_mul_inv, ← sum_mul, hsum, hw]

theorem Sector.rowMass_pos : 0 < r.rowMass i :=
  (r.rowMass_eq i).symm ▸ sum_pos (fun s _ => r.normalized_pos i s) ⟨.base, base_mem⟩

theorem Sector.budget_pos : 0 < r.budget :=
  add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun j _ => (r.rowMass_pos j).le)

theorem Sector.rowMass_coeff :
    r.rowMass i = 1 + ∑ D ∈ (r.poly i).terms, (r.poly i).coeff D :=
  have hw : r.normalized i (mainTerm r.k r.p i) = 1 := div_self (r.weight_pos _).ne'
  have he : ∑ D ∈ (r.poly i).terms, (r.poly i).coeff D =
      ∑ s ∈ r.rest i, r.normalized i s := by
    simpa using r.poly_sum i (fun _ => 1)
  by rw [r.rowMass_eq, ← add_sum_erase _ _ (mainTerm_mem (k := r.k) (p := r.p)),
    hw, he, Sector.rest]

theorem Sector.coeff_le_budget :
    ∑ D ∈ (r.poly i).terms, (r.poly i).coeff D ≤ r.budget :=
  calc
    _ ≤ r.rowMass i := (le_add_of_nonneg_left zero_le_one).trans_eq (r.rowMass_coeff i).symm
    _ ≤ ∑ j, r.rowMass j := single_le_sum (fun j _ => (r.rowMass_pos j).le) (mem_univ _)
    _ ≤ r.budget := le_add_of_nonneg_left zero_le_one

/-- The continued Laplace factor on the face where only gaps in J are active. -/
noncomputable def Sector.face (r : Sector n) (y : Gap n → ℝ) (q : ℂ)
    (J : Finset (Gap n)) : ℂ :=
  Complex.exp (-2 * q * ((∑ i, Real.log ((r.poly i).eval y J) : ℝ) : ℂ))

/-- The section 3 estimate with no abstract polynomial or ratio hypotheses. -/
theorem ladder_gap_bound {y : Gap n → ℝ} (hy : ∀ a, 0 ≤ y a ∧ y a ≤ 1)
    (q : ℂ) {S : Finset (Gap n)} (hS : S.Nonempty) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ‖gapDelta (r.face y q) S‖ ≤
      2 ^ (S.card - 1) * (2 * n / η * ‖q‖ * (1 + r.budget) ^ (2 * n * ‖q‖ + η)) *
        ∏ j ∈ S, y j ^ (η / S.card) :=
  gapDelta_polynomial_le hy q hS r.budget_pos.le hη hη' r.poly r.coeff_le_budget

variable {g : Gap n → ℝ} (hg : ∀ a, 0 ≤ g a)

include hg in
theorem Sector.ratio_bounds {q : ℝ} (hq : 0 ≤ q) :
    let α := position g false r.k
    let β := position g true r.p
    1 ≤ r.H α β q i / r.D α β q i ∧ r.H α β q i / r.D α β q i ≤ 1 + r.budget := by
  simpa only [r.ratio_eq i hg q] using
    (r.poly i).eval_bounds (gapValue_mem hg hq) (r.coeff_le_budget i) univ

include hg in
/-- The full physical expression decomposes exactly as a sum over active
supports. The empty support is the constant term. -/
theorem Sector.laplace_decomposition (q : ℝ) (z : ℂ) :
    let α := position g false r.k
    let β := position g true r.p
    Complex.exp (-2 * z * ((∑ i, Real.log (r.H α β q i / r.D α β q i) : ℝ) : ℂ)) =
      ∑ S ∈ univ.powerset, gapDelta (r.face (gapValue g q) z) S := by
  simp only [sum_gapDelta, Sector.face, r.ratio_eq _ hg q]

theorem Sector.empty_face (y : Gap n → ℝ) (q : ℂ) :
    gapDelta (r.face y q) ∅ = 1 := by
  simp [gapDelta, Sector.face, GapPolynomial.eval_empty]

end LadderBox.OrderedGaps
