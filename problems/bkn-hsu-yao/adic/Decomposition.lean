/- Model ID: GPT-6 (exact ID unavailable)
Iwasawa representatives and exact right coset equivalence over the 5-adic field.
-/
import Principal

noncomputable section
namespace BKN.Five
open Matrix

private lemma central_part (z : Fˣ) (h : ‖(z:F)‖ ≤ 1) :
    ∃ (d : ℕ) (w : Fˣ), ‖(w:F)‖ = 1 ∧ z = uniformizer^d * w :=
  let d := (z : F).valuation.toNat
  have hn := (Padic.norm_le_one_iff_val_nonneg (z : F)).mp h
  have he : ‖(z : F)‖ = ((5 : ℝ)^d)⁻¹ := by
    simpa only [d, ← zpow_natCast, Int.toNat_of_nonneg hn, ← zpow_neg, Nat.cast_ofNat]
      using Padic.norm_eq_zpow_neg_valuation z.ne_zero
  ⟨d, z / uniformizer^d, by
    simp only [Units.val_div_eq_div_val, norm_div, he, centralNorm, div_self (by positivity :
      ((5:ℝ)^d)⁻¹ ≠ 0)], (mul_div_cancel _ _).symm⟩

private lemma entries (A : SL) :
    good A ↔ (‖A 0 0‖ ≤ 1 ∧ ‖A 0 1‖ ≤ 1) ∧ (‖A 1 0‖ ≤ 1 ∧ ‖A 1 1‖ ≤ 1) := by
  simp [good, atMost, Fin.forall_fin_two, SpecialLinearGroup.coe_inv, adjugate_fin_two,
    and_left_comm, and_comm, and_assoc]

private lemma top_entry (m : ℤ) (x : F) (A : SL) (j : Fin 2) :
    ((triangular m x)⁻¹ * A) 0 j = (5:F)^(-m) * (A 0 j - x * A 1 j) := by
  simp [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, adjugate_fin_two, triangular,
    Matrix.mul_apply, Fin.sum_univ_two, mul_add, sub_eq_add_neg, mul_assoc, mul_left_comm]

private lemma bottom_entry (m : ℤ) (x : F) (A : SL) (j : Fin 2) :
    ((triangular m x)⁻¹ * A) 1 j = (5:F)^m * A 1 j := by
  simp [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, adjugate_fin_two, triangular,
    Matrix.mul_apply, Fin.sum_univ_two]

private lemma scale_iff (m : ℤ) (x : F) :
    ‖(5:F)^m * x‖ ≤ 1 ↔ ‖x‖ ≤ (5:ℝ)^m := by
  rw [norm_mul, diagonalInt, zpow_neg, inv_mul_le_iff₀ (by positivity), mul_one]

private lemma good_iff (m : ℤ) (x : F) (A : SL) :
    good ((triangular m x)⁻¹ * A) ↔
      (‖A 0 0 - x*A 1 0‖ ≤ (5:ℝ)^(-m) ∧ ‖A 0 1 - x*A 1 1‖ ≤ (5:ℝ)^(-m)) ∧
      (‖A 1 0‖ ≤ (5:ℝ)^m ∧ ‖A 1 1‖ ≤ (5:ℝ)^m) := by
  simp only [entries, top_entry, bottom_entry, scale_iff]

private lemma eliminate {a b c d : F} {m : ℤ}
    (hdet : ‖a*d - b*c‖ = 1) (hd : ‖d‖ = (5:ℝ)^m) :
    ‖a - b/d*c‖ ≤ (5:ℝ)^(-m) ∧ ‖b - b/d*d‖ ≤ (5:ℝ)^(-m) :=
  have hn : d ≠ 0 := norm_ne_zero_iff.mp (hd.symm ▸ (by positivity : (5:ℝ)^m ≠ 0))
  have eq : a - b/d*c = (a*d - b*c)/d := by
    rw [sub_div, mul_div_cancel_right₀ _ hn, div_mul_eq_mul_div]
  ⟨by rw [eq, norm_div, hdet, hd, one_div, zpow_neg],
    by simpa only [div_mul_cancel₀ _ hn, sub_self, norm_zero] using
      (show (0:ℝ) ≤ 5^(-m) by positivity)⟩

private lemma pivot {a b c d : F}
    (hdet : ‖a*d - b*c‖ = 1) (hl : ‖c‖ ≤ ‖d‖) :
    ∃ (m : ℤ) (x : F), (‖a - x*c‖ ≤ (5:ℝ)^(-m) ∧ ‖b - x*d‖ ≤ (5:ℝ)^(-m)) ∧
      (‖c‖ ≤ (5:ℝ)^m ∧ ‖d‖ ≤ (5:ℝ)^m) :=
  have hd : d ≠ 0 := fun hd =>
    have hc : c = 0 := norm_eq_zero.mp
      (le_antisymm (hl.trans (by rw [hd, norm_zero])) (norm_nonneg c))
    zero_ne_one (α := ℝ) (by simpa only [hd, hc, mul_zero, sub_zero, norm_zero] using hdet)
  have he : ‖d‖ = (5:ℝ)^(-d.valuation) :=
    by simpa only [Nat.cast_ofNat] using Padic.norm_eq_zpow_neg_valuation hd
  ⟨-d.valuation, b/d, eliminate hdet he, hl.trans he.le, he.le⟩

private lemma sl_part (A : SL) :
    ∃ (m : ℤ) (x : F) (k : SL), good k ∧ A = triangular m x * k :=
  have hdet : ‖A 0 0 * A 1 1 - A 0 1 * A 1 0‖ = 1 := by
    rw [← Matrix.det_fin_two, A.det_coe, norm_one]
  have hrev : ‖A 0 1 * A 1 0 - A 0 0 * A 1 1‖ = 1 :=
    (norm_sub_rev _ _).trans hdet
  (le_total ‖A 1 0‖ ‖A 1 1‖).elim
    (fun h =>
      let ⟨m,x,hh⟩ := pivot hdet h
      ⟨m,x,_, (good_iff m x A).mpr hh, (mul_inv_cancel_left _ A).symm⟩)
    (fun h =>
      let ⟨m,x,ht,hb⟩ := pivot hrev h
      ⟨m,x,_, (good_iff m x A).mpr ⟨ht.symm, hb.symm⟩, (mul_inv_cancel_left _ A).symm⟩)

lemma decomp (g : G) (h : ‖(g.1:F)‖ ≤ 1) :
    ∃ (d : ℕ) (mn : ℤ × ℤ) (p : F × F) (k : G),
      K k ∧ g = sample d mn.1 mn.2 p * k :=
  let ⟨d,z,hz,ez⟩ := central_part g.1 h
  let ⟨i,x,k,hk,ek⟩ := sl_part g.2.1
  let ⟨j,y,l,hl,el⟩ := sl_part g.2.2
  ⟨d, (i,j), (x,y), (z,k,l), ⟨hz,hk,hl⟩, Prod.ext ez (Prod.ext ek el)⟩

private lemma same_exponent (m m' : ℤ) (x y : F)
    (h : good ((triangular m x)⁻¹ * triangular m' y)) : m = m' :=
  (exponent_triangular m x).symm.trans <| Eq.trans
    (by simpa only [mul_inv_cancel_left] using
      (congrArg logFive (bottom_right (triangular m x) _ h)).symm) (exponent_triangular m' y)

private lemma same_tri (m : ℤ) (x y : F) :
    good ((triangular m x)⁻¹ * triangular m y) ↔ ‖y-x‖ ≤ (5:ℝ)^(-(2*m)) :=
  have eq : -(2*m) = -m - m := by omega
  have hb : ‖y*(5:F)^(-m) - x*(5:F)^(-m)‖ ≤ (5:ℝ)^(-m) ↔
      ‖y-x‖ ≤ (5:ℝ)^(-(2*m)) := by
    rw [← sub_mul, norm_mul, diagonalInt, neg_neg, eq, zpow_sub₀ (by norm_num : (5:ℝ) ≠ 0),
      le_div_iff₀ (by positivity)]
  (good_iff m x (triangular m y)).trans <| by
    simpa only [triangular, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, sub_zero, diagonalInt, norm_zero, neg_neg, le_refl, true_and, and_true,
      show (0:ℝ) ≤ 5^m by positivity] using hb

private lemma sl_equiv (m m' : ℤ) (x y : F) :
    good ((triangular m x)⁻¹ * triangular m' y) ↔
      m = m' ∧ ‖y-x‖ ≤ (5:ℝ)^(-(2*m)) :=
  have move (he : m = m') :=
    congrArg (fun n => good ((triangular m x)⁻¹ * triangular n y)) he
  ⟨fun h =>
    have he := same_exponent m m' x y h
    ⟨he, (same_tri m x y).mp (Eq.mpr (move he) h)⟩,
   fun ⟨he,hy⟩ => Eq.mp (move he) ((same_tri m x y).mpr hy)⟩

lemma sample_equiv (d d' : ℕ) (i i' : ℤ × ℤ) (p p' : F × F) :
    K ((sample d i.1 i.2 p)⁻¹ * sample d' i'.1 i'.2 p') ↔
      d = d' ∧ i = i' ∧ ‖p'.1 - p.1‖ ≤ (5:ℝ)^(-(2*i.1)) ∧
        ‖p'.2 - p.2‖ ≤ (5:ℝ)^(-(2*i.2)) := by
  have hd (h : K ((sample d i.1 i.2 p)⁻¹ * sample d' i'.1 i'.2 p')) : d = d' := by
    simpa only [mul_inv_cancel_left, degree_sample, Nat.cast_inj] using
      (degree_right (sample d i.1 i.2 p) _ h).symm
  exact ⟨fun h =>
    let ⟨h₁,hx⟩ := (sl_equiv _ _ _ _).mp h.2.1
    let ⟨h₂,hy⟩ := (sl_equiv _ _ _ _).mp h.2.2
    ⟨hd h,Prod.ext h₁ h₂,hx,hy⟩,
    fun ⟨he,hi,hx,hy⟩ =>
      ⟨by simp [sample,he],
        (sl_equiv _ _ _ _).mpr ⟨congrArg Prod.fst hi,hx⟩,
        (sl_equiv _ _ _ _).mpr ⟨congrArg Prod.snd hi,hy⟩⟩⟩

end BKN.Five
#print axioms BKN.Five.decomp
#print axioms BKN.Five.sample_equiv
